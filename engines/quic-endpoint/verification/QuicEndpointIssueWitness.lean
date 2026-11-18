import QuicEndpointIssue
import CryptoSpec.AeadValid

/-!
# Witnesses for connection ID issuance (review S4, S6)

1. A source instance (`source`) meets every `Crypto` field: connection IDs are
   the index as 8 big-endian bytes, `idSpace = 2^64`, and a reset token is the
   ID padded with zeros to 16 bytes, so both are one-to-one below `idSpace`.
5. Exhaustion: a state whose counter is at `idSpace` has no `.issueId` and no
   `.issuePreferred` operation.
-/

namespace QuicEndpointSpec.IssueWitness

open QuicEndpointSpec

/-- `n` as 8 big-endian bytes. -/
def be8 (n : Nat) : Bytes :=
  [n / 72057594037927936, n / 281474976710656, n / 1099511627776, n / 4294967296,
    n / 16777216, n / 65536, n / 256, n].map UInt8.ofNat

theorem be8_length (n : Nat) : (be8 n).length = 8 := by simp [be8]

theorem be8_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (e : be8 a = be8 b) : a = b := by
  simp only [be8, List.map_cons, List.map_nil, List.cons.injEq] at e
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, -⟩ := e
  have t1 := congrArg UInt8.toNat e1
  have t2 := congrArg UInt8.toNat e2
  have t3 := congrArg UInt8.toNat e3
  have t4 := congrArg UInt8.toNat e4
  have t5 := congrArg UInt8.toNat e5
  have t6 := congrArg UInt8.toNat e6
  have t7 := congrArg UInt8.toNat e7
  have t8 := congrArg UInt8.toNat e8
  simp only [UInt8.toNat_ofNat'] at t1 t2 t3 t4 t5 t6 t7 t8
  simp only [Nat.reducePow] at ha hb t1 t2 t3 t4 t5 t6 t7 t8
  omega

/-- The ID padded with zeros and cut to 16 bytes. -/
def pad16 (id : Bytes) : Bytes := (id ++ List.replicate 16 0).take 16

theorem pad16_be8 (n : Nat) : pad16 (be8 n) = be8 n ++ List.replicate 8 0 := by
  simp [pad16, List.take_append, be8_length]

/-- `n` in unary: `n` ones, then a zero. Prefix-free. -/
def unary (n : Nat) : Bytes := List.replicate n 1 ++ [0]

theorem unary_cancel : ∀ {a b : Nat} {x y : Bytes}, unary a ++ x = unary b ++ y → a = b ∧ x = y
  | 0, 0, x, y, h => by simpa [unary] using h
  | 0, b + 1, x, y, h => by simp [unary, List.replicate_succ] at h
  | a + 1, 0, x, y, h => by simp [unary, List.replicate_succ] at h
  | a + 1, b + 1, x, y, h => by
    simp only [unary, List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
    have := unary_cancel (a := a) (b := b) (x := x) (y := y) (by simpa [unary] using h)
    exact ⟨by omega, this.2⟩

/-- A byte field: its length in unary, then its bytes. Prefix-free. -/
def field (l : Bytes) : Bytes := unary l.length ++ l

theorem field_cancel {l l' x y : Bytes} (h : field l ++ x = field l' ++ y) : l = l' ∧ x = y := by
  simp only [field, List.append_assoc] at h
  obtain ⟨len, rest⟩ := unary_cancel h
  exact List.append_inj rest len

def kindCode : TokenKind → Nat
  | .retry => 0
  | .newToken => 1

def versionCode : Version → Nat
  | .v1 => 0
  | .v2 => 1

def portCode : Option (Fin 65536) → Nat
  | none => 0
  | some p => p.val + 1

theorem kindCode_inj {a b : TokenKind} (h : kindCode a = kindCode b) : a = b := by
  cases a <;> cases b <;> simp_all [kindCode]

theorem versionCode_inj {a b : Version} (h : versionCode a = versionCode b) : a = b := by
  cases a <;> cases b <;> simp_all [versionCode]

theorem portCode_inj {a b : Option (Fin 65536)} (h : portCode a = portCode b) : a = b := by
  cases a <;> cases b <;> simp_all [portCode]
  exact Fin.ext h

/-- A token: every claim and the nonce, each prefix-free. -/
def token (c : TokenClaims) (n : Nat) : Bytes :=
  unary (kindCode c.kind) ++ (unary (versionCode c.version) ++ (field c.address ++
    (unary (portCode c.port) ++ (unary c.expires ++ (field c.original ++
    (field c.retrySource ++ (field c.initialSource ++ unary n)))))))

theorem token_inj {c d : TokenClaims} {a b : Nat} (e : token c a = token d b) : c = d ∧ a = b := by
  obtain ⟨ck, cv, ca, cp, ce, co, cr, ci⟩ := c
  obtain ⟨dk, dv, da, dp, de, dor, dr, di⟩ := d
  simp only [token] at e
  obtain ⟨k, e⟩ := unary_cancel e
  obtain ⟨v, e⟩ := unary_cancel e
  obtain ⟨ad, e⟩ := field_cancel e
  obtain ⟨p, e⟩ := unary_cancel e
  obtain ⟨x, e⟩ := unary_cancel e
  obtain ⟨o, e⟩ := field_cancel e
  obtain ⟨r, e⟩ := field_cancel e
  obtain ⟨i, e⟩ := field_cancel e
  have n := (unary_cancel (x := []) (y := []) (by simpa using e)).1
  rw [kindCode_inj k, versionCode_inj v, portCode_inj p, ad, x, o, r, i]
  exact ⟨rfl, n⟩

open Classical in
noncomputable def claimsOf (t : Bytes) : Option TokenClaims :=
  if h : ∃ p : TokenClaims × Nat, token p.1 p.2 = t then some (Classical.choose h).1 else none

theorem claimsOf_token (c : TokenClaims) (n : Nat) : claimsOf (token c n) = some c := by
  have h : ∃ p : TokenClaims × Nat, token p.1 p.2 = token c n := ⟨(c, n), rfl⟩
  rw [claimsOf, dite_eq_left_of_eq_true (eq_true h)]
  exact congrArg some (token_inj (Classical.choose_spec h)).1

theorem claimsOf_nil : claimsOf [] = none := by
  simp [claimsOf, token, unary]

theorem retry_tag_length (key nonce aad : Bytes) : (retryAead key nonce aad []).length = 16 := by
  simp only [retryAead, List.length_map]
  rw [(CryptoSpec.gcmSeal_length_recover CryptoSpec.aes128 CryptoSpec.length_aesCipher _ _ _ _).1]
  simp [QuicSpec.toWire]

/-- Witness 1: a source meeting every `Crypto` field. -/
noncomputable def source : Crypto where
  connectionId := be8
  destinationId := be8
  resetToken := pad16
  retryTag v unused dcid scid tok original :=
    retryAead (QuicSpec.retryKey v.proto) (QuicSpec.retryNonce v.proto)
      (QuicSpec.retryPseudoPacket original (QuicSpec.retryWithoutTag v.proto unused dcid scid tok)) []
  retryTagSize _ _ _ _ _ _ := retry_tag_length _ _ _
  retryTagAead _ _ _ _ _ _ := rfl
  issueToken := token
  tokenClaims := claimsOf
  resetPrefix _ n := List.replicate n 0
  tokenKind t := (claimsOf t).map TokenClaims.kind
  emptyTokenKind := by simp [claimsOf_nil]
  issuedNonempty _ _ := by simp [token, unary]
  tokenKindCorrect _ _ h := by simp [h]
  equalToken a b := decide (a = b)
  issuedClaims := claimsOf_token
  tokenUnique _ _ _ _ e := token_inj e
  resetSize _ := by simp [pad16]
  idSpace := 2 ^ 64
  idsDistinct _ _ ha hb e := be8_inj ha hb e
  tokensDistinct a b ha hb e := by
    simp only [pad16_be8] at e
    exact be8_inj ha hb (List.append_cancel_right e)
  prefixSize _ _ := by simp
  equalCorrect _ _ := by simp
  flowLabel _ _ := 1
  flowLabelSize _ _ := by decide
  flowLabelNonzero _ _ := by decide

/-- The source gives different IDs and tokens at indices 0 and 1. -/
example : source.connectionId 0 ≠ source.connectionId 1 ∧
    source.resetToken (source.connectionId 0) ≠ source.resetToken (source.connectionId 1) :=
  restart_fresh (crypto := source) (show 0 < 2 ^ 64 by decide) (show 1 < 2 ^ 64 by decide) (by decide)

/-- Failure case of the contract: a source that gives one fixed ID meets no
`idsDistinct` with an `idSpace` of two or more, and the same holds for its
tokens. -/
theorem constant_source_fails :
    ¬ (∀ a b : Nat, a < 2 → b < 2 → (fun _ : Nat => be8 7) a = (fun _ : Nat => be8 7) b → a = b) ∧
    ¬ (∀ a b : Nat, a < 2 → b < 2 →
      pad16 ((fun _ : Nat => be8 7) a) = pad16 ((fun _ : Nat => be8 7) b) → a = b) :=
  ⟨fun h => absurd (h 0 1 (by decide) (by decide) rfl) (by decide),
    fun h => absurd (h 0 1 (by decide) (by decide) rfl) (by decide)⟩

/-- Witness 5: at the counter `idSpace` the source is exhausted, and no
operation issues an ID. -/
theorem exhausted (port : ConnectionPort) (s : State) (full : s.next = source.idSpace) :
    (¬ ∃ b rpt output after, Operation source port s (.issueId b rpt) output after) ∧
      ¬ ∃ b output after, Operation source port s (.issuePreferred b) output after :=
  ⟨exhausted_no_issue full.ge, exhausted_no_preferred full.ge⟩

#print axioms source
#print axioms exhausted
#print axioms constant_source_fails

end QuicEndpointSpec.IssueWitness
