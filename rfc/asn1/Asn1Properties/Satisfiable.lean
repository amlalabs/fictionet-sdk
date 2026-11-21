import Asn1Properties.Content

set_option autoImplicit false

/-!
# `DecoderCorrect` and `EncoderCorrect` are satisfiable, and doing nothing fails them

* `specDecoder` meets `DecoderCorrect` (`specDecoder_correct`). It answers
  with a value exactly when the input is a valid encoding, and otherwise with
  an error `MessageFails` allows. That an error always exists is
  `valid_or_messageFails`: the spec's rejection relation covers every input its
  acceptance relation leaves out, for every well-formed schema.
* `specEncoder` meets `EncoderCorrect` (`specEncoder_correct`).
* Both do real work: on the RFC 8410 Section 10.3 Ed25519 algorithm
  identifier, the decoder answers with a value and the encoder writes octets
  (`specDecoder_decodes_ed25519`, `specEncoder_writes_ed25519`).
* The decoder that rejects everything and the encoder that writes nothing
  fail the spec (`rejectAll_not_decoderCorrect`, `silent_not_encoderCorrect`):
  X.690 7.3 and 8.1.1 make a receiver accept a valid encoding and a sender
  write one.
-/

namespace Asn1Spec

open Classical

theorem lengthEncodable_small (n : Nat) (h : n < 256) : LengthEncodable n := by
  unfold LengthEncodable
  rw [base256_length_one n h]
  simp

/-- A decoder: the value of a valid encoding, or an error `MessageFails`
allows. Its choices are classical; what it needs from the spec is
`valid_or_messageFails`. -/
noncomputable def specDecoder (s : Schema) (b : Bytes) : Except Error Value :=
  if h : ∃ v, Decodes s b v then .ok (Classical.choose h)
  else if h' : ∃ e, MessageFails s b e then .error (Classical.choose h')
  else .error .truncated

theorem specDecoder_correct : DecoderCorrect specDecoder := by
  intro s hs b
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    unfold specDecoder at hv
    split at hv
    · rename_i h
      simp only [Except.ok.injEq] at hv
      subst hv
      exact Classical.choose_spec h
    · split at hv <;> cases hv
  · intro hv
    refine ⟨Classical.choose hv, ?_⟩
    simp [specDecoder, hv]
  · intro e he
    unfold specDecoder at he
    split at he
    · cases he
    · rename_i hnv
      split at he
      · rename_i h'
        simp only [Except.error.injEq] at he
        subst he
        exact Classical.choose_spec h'
      · rename_i hne
        rcases valid_or_messageFails s hs b with hv | hm
        · exact absurd hv hnv
        · exact absurd hm hne

/-- An encoder: an encoding whenever one exists under a well-formed sender
schema. -/
noncomputable def specEncoder (s : Schema) (v : Value) : Option Bytes :=
  if h : WellFormed s.closed ∧ ∃ b, Encodes s v b then some (Classical.choose h.2) else none

theorem specEncoder_correct : EncoderCorrect specEncoder := by
  intro s _ v
  refine ⟨?_, ?_⟩
  · intro b hb
    unfold specEncoder at hb
    split at hb
    · rename_i h
      simp only [Option.some.injEq] at hb
      subst hb
      exact ⟨h.1, Classical.choose_spec h.2⟩
    · cases hb
  · intro hwf he
    have h : WellFormed s.closed ∧ ∃ b, Encodes s v b := ⟨hwf, he⟩
    refine ⟨Classical.choose h.2, ?_⟩
    unfold specEncoder
    split
    · rfl
    · rename_i hn; exact absurd h hn

/-! ## Real work: the Ed25519 algorithm identifier (RFC 8410 Section 10.3) -/

/-- `SEQUENCE { algorithm OBJECT IDENTIFIER }`: AlgorithmIdentifier with its
parameters absent, as RFC 8410 Section 3 requires for Ed25519. -/
def algIdSchema : Schema := .sequence [(.oid, .required)] false

/-- id-Ed25519 { 1 3 101 112 } (RFC 8410 Section 3). -/
def ed25519AlgId : Value := .sequence [some (.oid [1, 3, 101, 112])] []

/-- RFC 8410 Section 10.3: `30 05 06 03 2B 65 70`. -/
def ed25519AlgIdDer : Bytes := [0x30, 0x05, 0x06, 0x03, 0x2B, 0x65, 0x70]

theorem algIdSchema_wellFormed : WellFormed algIdSchema := by
  refine WellFormed.sequence ?_ ?_ ?_ ?_
  · intro f hf
    simp only [List.mem_singleton] at hf
    subst hf
    exact WellFormed.prim (k := .oid) rfl trivial
  · intro i j a b hij hi hj _
    cases i with
    | zero => cases j with
      | zero => omega
      | succ j => simp at hj
    | succ i => simp at hi
  · intro h; cases h
  · intro s d h; simp at h

theorem ed25519_oid_node : Enc .oid (.oid [1, 3, 101, 112]) (.prim (Tag.univ 6) [0x2B, 0x65, 0x70]) := by
  refine Enc.prim (k := .oid) rfl (by simp [Schema.IsNamedBits]) ?_ trivial trivial
  refine ⟨[1, 3, 101, 112], ⟨[0x2B], [[0x65], [0x70]], rfl, ?_, ?_⟩, rfl⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals exact ⟨[], _, rfl, by decide, by simp, by simp⟩
  · decide

theorem ed25519AlgId_encodes : Encodes algIdSchema ed25519AlgId ed25519AlgIdDer := by
  refine ⟨.cons (Tag.univ 16) [.prim (Tag.univ 6) [0x2B, 0x65, 0x70]], ?_, ?_, ?_⟩
  · simp only [algIdSchema, ed25519AlgId, Schema.closed, List.map_cons, List.map_nil]
    have := Enc.sequence (fs := [(Schema.oid, Presence.required)]) (ext := false)
      (vs := [some (.oid [1, 3, 101, 112])]) (xs := [])
      (EncFields.present ed25519_oid_node (by intro d hd; cases hd) EncFields.nil)
      (fun _ => rfl) (by simp) (by intro x rest h; cases h)
    simpa [Schema.closed] using this
  · refine LengthsOk.cons ?_ ?_
    · exact lengthEncodable_small _ (by decide)
    · intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact LengthsOk.prim (lengthEncodable_small _ (by decide))
  · decide

theorem ed25519AlgId_decodes : Decodes algIdSchema ed25519AlgIdDer ed25519AlgId := by
  obtain ⟨n, hn, hl, he⟩ := ed25519AlgId_encodes
  refine ⟨n, ?_, hl, he⟩
  simpa [algIdSchema, Schema.closed] using hn

theorem specDecoder_decodes_ed25519 :
    ∃ v, specDecoder algIdSchema ed25519AlgIdDer = .ok v ∧ Decodes algIdSchema ed25519AlgIdDer v :=
  match h : specDecoder algIdSchema ed25519AlgIdDer with
  | .ok v => ⟨v, rfl, (specDecoder_correct _ algIdSchema_wellFormed _).1 v h⟩
  | .error _ => by
    obtain ⟨v, hv⟩ := (specDecoder_correct _ algIdSchema_wellFormed _).2.1 ⟨_, ed25519AlgId_decodes⟩
    rw [h] at hv; cases hv

theorem specEncoder_writes_ed25519 :
    ∃ b, specEncoder algIdSchema ed25519AlgId = some b ∧ Encodes algIdSchema ed25519AlgId b := by
  have hwf : WellFormed algIdSchema.closed := by
    simpa [algIdSchema, Schema.closed] using algIdSchema_wellFormed
  obtain ⟨b, hb⟩ := (specEncoder_correct _ algIdSchema_wellFormed ed25519AlgId).2 hwf
    ⟨_, ed25519AlgId_encodes⟩
  exact ⟨b, hb, ((specEncoder_correct _ algIdSchema_wellFormed ed25519AlgId).1 b hb).2⟩

/-! ## Doing nothing does not meet the spec -/
/-! ## Doing nothing does not meet the spec -/

theorem closed_boolean : Schema.boolean.closed = .boolean := by
  rw [Schema.closed.eq_def]

/-- X.690 8.2.2 and 11.1: BOOLEAN TRUE is `01 01 FF`. -/
theorem boolean_true_decodes : Decodes .boolean [0x01, 0x01, 0xFF] (.boolean true) :=
  ⟨.prim (Tag.univ 1) [0xFF],
    Enc.prim (k := .boolean) rfl (by simp [Schema.IsNamedBits]) (Or.inr ⟨rfl, rfl⟩) trivial trivial,
    LengthsOk.prim (lengthEncodable_small _ (by decide)), by decide⟩

theorem boolean_true_encodes : Encodes .boolean (.boolean true) [0x01, 0x01, 0xFF] := by
  unfold Encodes
  rw [closed_boolean]
  exact boolean_true_decodes

theorem boolean_wellFormed : WellFormed .boolean := WellFormed.prim (k := .boolean) rfl trivial

/-- A receiver that rejects every input is not a DER receiver. -/
theorem rejectAll_not_decoderCorrect (e : Error) :
    ¬ DecoderCorrect (fun _ _ => .error e) := by
  intro h
  obtain ⟨v, hv⟩ := (h .boolean boolean_wellFormed [0x01, 0x01, 0xFF]).2.1
    ⟨_, boolean_true_decodes⟩
  cases hv

/-- A sender that writes nothing is not a DER sender. -/
theorem silent_not_encoderCorrect : ¬ EncoderCorrect (fun _ _ => none) := by
  intro h
  obtain ⟨b, hb⟩ := (h .boolean boolean_wellFormed (.boolean true)).2
    (by rw [closed_boolean]; exact boolean_wellFormed) ⟨_, boolean_true_encodes⟩
  cases hb

end Asn1Spec
