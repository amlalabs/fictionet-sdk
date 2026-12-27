module

public import JoseProofs.Lemmas.Interface

@[expose] public section

open Aeneas.Std Wire

namespace JoseProtoSpec

private theorem lastMembers_sublist (members : Object) : (lastMembers members).Sublist members := by
  induction members with
  | nil => exact .slnil
  | cons field rest ih =>
    unfold lastMembers
    split
    · exact .cons field ih
    · exact .cons_cons field ih

/-- Keeping the last occurrence of each decoded name yields an object with
at most one value per name. -/
theorem lastMembers_unique (members : Object) : NamesUnique (lastMembers members) := by
  induction members with
  | nil => simp [NamesUnique, lastMembers]
  | cons field rest ih =>
    unfold lastMembers
    split
    · exact ih
    next kept =>
      apply List.nodup_cons.mpr
      refine ⟨?_, ih⟩
      intro repeated
      obtain ⟨other, present, agrees⟩ := List.mem_map.mp repeated
      have inSource := (lastMembers_sublist rest).subset present
      exact kept (List.any_eq_true.mpr ⟨other, inSource, by simp [agrees]⟩)

theorem readHeader_iff (expected : Bytes) (members : Object) (typ : Bytes) :
    readHeader expected members = some typ ↔ HeaderGrammar expected members ∧ typ = expected := by
  constructor
  · intro h
    unfold readHeader at h
    split at h
    · rename_i hc
      cases h
      have h1 := hc.1
      have h2 := hc.2.1
      have h3 := hc.2.2.1
      have hr := hc.2.2.2
      exact ⟨{
        unique := h1
        nonempty := h2
        alg := h3
        typ := hr.1
        crit := hr.2.1
        encoded := hr.2.2.1
        cty := hr.2.2.2
      }, rfl⟩
    · cases h
  · rintro ⟨hg, rfl⟩
    unfold readHeader
    rw [ite_eq_left (by
      refine ⟨hg.unique, hg.nonempty, hg.alg, ?_⟩
      exact ⟨hg.typ, hg.crit, hg.encoded, hg.cty⟩)]

theorem header_unambiguous {expected : Bytes} {members : Object} {a b : Bytes}
    (ha : readHeader expected members = some a) (hb : readHeader expected members = some b) :
    a = b :=
  (readHeader_iff .. |>.mp ha).2.trans (readHeader_iff .. |>.mp hb).2.symm

theorem lookup_unique {members : Object} {fieldName : Bytes} {a b : Value}
    (h : NamesUnique members) (ha : (fieldName, a) ∈ members) (hb : (fieldName, b) ∈ members) : a = b := by
  induction members with
  | nil => simp at ha
  | cons pair tail ih =>
    obtain ⟨key, value⟩ := pair
    change (key :: tail.map Prod.fst).Nodup at h
    rw [List.nodup_cons] at h
    simp only [List.mem_cons, Prod.mk.injEq] at ha hb
    rcases ha with headA | ha <;> rcases hb with headB | hb
    · exact headA.2.trans headB.2.symm
    · exact (h.1 (List.mem_map.mpr ⟨(fieldName, b), hb, headA.1⟩)).elim
    · exact (h.1 (List.mem_map.mpr ⟨(fieldName, a), ha, headB.1⟩)).elim
    · exact ih h.2 ha hb

theorem readOptional_iff {α : Type} (view : Value → Option α)
    (member : Option Value) (claim : Option α) :
    readOptional view member = some claim ↔ OptionalClaim view member claim := by
  cases member with
  | none => simp [readOptional, OptionalClaim, eq_comm]
  | some value =>
    cases h : view value <;> simp [readOptional, OptionalClaim, h, eq_comm]

theorem readClaims_iff (members : Object) (claims : Claims) :
    readClaims members = some claims ↔ ClaimsGrammar members claims := by
  cases claims with
  | mk iss sub aud exp nbf iat jti =>
    unfold readClaims ClaimsGrammar NamesUnique
    split <;> rename_i h
    · simp [h]
    · simp only [not_not.mp h, true_and]
      simp only [← readOptional_iff]
      generalize readOptional TextValue (lookup (utf8 "iss") members) = readIss
      generalize readOptional TextValue (lookup (utf8 "sub") members) = readSub
      generalize readOptional AudienceValue (lookup (utf8 "aud") members) = readAud
      generalize readOptional NumberValue (lookup (utf8 "exp") members) = readExp
      generalize readOptional NumberValue (lookup (utf8 "nbf") members) = readNbf
      generalize readOptional NumberValue (lookup (utf8 "iat") members) = readIat
      generalize readOptional TextValue (lookup (utf8 "jti") members) = readJti
      cases readIss <;> simp
      cases readSub <;> simp
      cases readAud <;> simp
      cases readExp <;> simp
      cases readNbf <;> simp
      cases readIat <;> simp
      cases readJti <;> simp [Claims.mk.injEq]

theorem claims_unambiguous {members : Object} {a b : Claims}
    (ha : ClaimsGrammar members a) (hb : ClaimsGrammar members b) : a = b :=
  Option.some.inj ((readClaims_iff .. |>.mpr ha).symm.trans (readClaims_iff .. |>.mpr hb))

theorem compact_signing_prefix (base64url : Bytes → Bytes) (header payload signature : Bytes) :
    (compact base64url header payload signature).take
      (signingInput base64url header payload).length =
      base64url header ++ [dot] ++ base64url payload := by
  unfold compact
  rw [List.append_assoc, List.take_left]
  rfl

theorem thumbprint_members_ordered :
    ([utf8 "crv", utf8 "kty", utf8 "x"] : List Bytes).Pairwise
      (fun a b => (a.headD 0#u8).val < (b.headD 0#u8).val) := by decide

theorem thumbprint_input_length (encode64 : Bytes → Bytes) (key : Bytes)
    (h : (encode64 key).length = 43) : (thumbprintInput encode64 key).length = 79 := by
  have prefixSize : (utf8 "{\"crv\":\"Ed25519\",\"kty\":\"OKP\",\"x\":\"").length = 34 := by decide
  have suffix : (utf8 "\"}").length = 2 := by decide
  simp [thumbprintInput, h, prefixSize, suffix]

/-- The required members of a typed OKP object give the canonical UTF-8
hash input, including when the object also carries a private seed. -/
theorem thumbprint_input_uses_public_members (encode64 : Bytes → Bytes) (key : Bytes)
    (members : Object) (seed : Option Bytes) (h : JwkGrammar encode64 members key seed) :
    thumbprintInputFromMembers members = some (thumbprintInput encode64 key) := by
  have fixedMembers : utf8 "{\"crv\":\"" ++ utf8 "Ed25519" ++ utf8 "\",\"kty\":\"" ++
      utf8 "OKP" ++ utf8 "\",\"x\":\"" = utf8 "{\"crv\":\"Ed25519\",\"kty\":\"OKP\",\"x\":\"" := by decide
  unfold thumbprintInputFromMembers thumbprintInput
  rw [h.kty, h.crv, h.x]
  change some (_ ++ encode64 key ++ utf8 "\"}") = _
  rw [fixedMembers]

theorem thumbprint_uses_public_members (encode64 : Bytes → Bytes) (key : Bytes)
    (members : Object) (seed : Option Bytes) (h : JwkGrammar encode64 members key seed) :
    thumbprintFromMembers encode64 members = some (thumbprint encode64 key) := by
  rw [thumbprintFromMembers, thumbprint_input_uses_public_members encode64 key members seed h]
  rfl

end JoseProtoSpec
