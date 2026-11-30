import Asn1.Witnesses.Fixtures
import Charsets.Iso2022
import Charsets.Repertoire

section

namespace Asn1Spec
/-! ## Boundary examples -/

/-- An extensible type can be encoded when all its emitted fields are known. -/
example : Encodes (.sequence [] true) (.sequence [] []) [0x30, 0] := by
  refine ⟨.cons (Tag.univ 16) [], ?_, ?_, rfl⟩
  · simp only [Schema.closed, List.map_nil]
    refine Enc.sequence EncFields.nil ?_ ?_ ?_ <;> simp
  · exact LengthsOk.cons (by simp [LengthEncodable, Node.encodeAll, base256]) (by simp)

/-- Strict sender encoding cannot forward an opaque extension tail. -/
example {fs : List (Schema × Presence)} {ext : Bool} {vs : List (Option Value)}
    {xs : List Node} {b : Bytes}
    (h : Encodes (.sequence fs ext) (.sequence vs xs) b) : xs = [] := by
  obtain ⟨n, hn, _, _⟩ := h
  simp only [Schema.closed] at hn
  cases hn with
  | prim hk _ _ _ _ => simp [Schema.primKind] at hk
  | sequence _ hx _ _ => exact hx rfl

/-- End of constructed contents is not a truncated child header. -/
example (e : Error) : ¬ SplitFails [] e := by
  intro h
  cases h with
  | here hn _ => exact hn rfl
  | next hr _ => simp [readTlv, readIdentifier] at hr

/-- An omitted default still denotes a value of its component type. -/
example {s : Schema} {d v : Value}
    (h : EncFields [(s, .default d)] [some v] []) : ∃ n, Enc s v n := by
  cases h with
  | defaultOmitted _ hv _ => exact ⟨_, hv⟩

/-- Resolving an open field to BOOLEAN preserves the DER TRUE rule. -/
example : ¬ Enc (.openType .boolean) (.openType (.prim (Tag.univ 1) [1]))
    (.prim (Tag.univ 1) [1]) := by
  have booleanContents : ∀ v n, Enc .boolean v n → n ≠ .prim (Tag.univ 1) [1] := by
    intro v n h
    cases h with
    | prim hk _ hp _ _ =>
      simp [Schema.primKind] at hk
      cases hk
      intro he
      cases he
      simp [PrimDecodes] at hp
  have assigned : ∀ v n, Enc (.openType .boolean) v n → ∃ w, Enc .boolean w n := by
    intro v n h
    cases h with
    | prim hk _ _ _ _ => simp [Schema.primKind] at hk
    | openType hv => exact ⟨_, hv⟩
  intro h
  obtain ⟨w, hw⟩ := assigned _ _ h
  exact booleanContents w _ hw rfl

/-- A well-encoded integer does not create a new enumeration member. -/
example {n : Node} : ¬ Enc (.enumerated [0, 1]) (.enumerated 2) n := by
  intro h
  cases h with
  | prim _ _ _ _ hv => simp [Schema.ValueOk] at hv

/-- User tags cannot claim a reserved universal identifier. -/
example : ¬ WellFormed (.tagged (Tag.univ 0) .implicit .integer) := by
  intro h
  cases h with
  | prim hk _ => simp [Schema.primKind] at hk
  | tagged _ ht _ => exact ht rfl

/-- A reversed SIZE range has no legal subtype declaration. -/
example : ¬ SizeRange.Nonempty ⟨2, some 1⟩ := by
  simp [SizeRange.Nonempty, SizeRange.Contains]

/-! ## Standard examples

These are the published values, not round trips through an implementation.
The RFC 8410 examples exercise the DER layer used by the key and TLS specs.
-/

/-- X.690 8.19.5: the OID {2 999 3} has contents 88 37 03. -/
example : base128 1079 = [8, 55] ∧
    markContinuation [8, 55] = [0x88, 0x37] ∧
    Node.encode (.prim (Tag.univ 6) [0x88, 0x37, 0x03]) =
      [0x06, 0x03, 0x88, 0x37, 0x03] := by decide +kernel

/-- X.690 11.7: all three valid GeneralizedTime examples. -/
example :
    GenTimeContent "19920521000000Z".toUTF8.toList ⟨1992, 5, 21, 0, 0, 0, []⟩ ∧
    GenTimeContent "19920622123421Z".toUTF8.toList ⟨1992, 6, 22, 12, 34, 21, []⟩ ∧
    GenTimeContent "19920722132100.3Z".toUTF8.toList ⟨1992, 7, 22, 13, 21, 0, [3]⟩ := by
  simp only [GenTimeContent, ValidDate]
  decide +kernel

/-- X.690 11.7: incorrect midnight and both trailing-zero examples fail. -/
example :
    ¬ GenTimeContent "19920520240000Z".toUTF8.toList ⟨1992, 5, 20, 24, 0, 0, []⟩ ∧
    ¬ GenTimeContent "19920622123421.0Z".toUTF8.toList ⟨1992, 6, 22, 12, 34, 21, [0]⟩ ∧
    ¬ GenTimeContent "19920722132100.30Z".toUTF8.toList ⟨1992, 7, 22, 13, 21, 0, [3, 0]⟩ := by
  simp only [GenTimeContent, ValidDate]
  decide +kernel

/-- X.690 11.8.4 and 11.8.5: all five UTCTime examples. -/
example :
    UtcTimeContent "920521000000Z".toUTF8.toList ⟨92, 5, 21, 0, 0, 0⟩ ∧
    UtcTimeContent "920622123421Z".toUTF8.toList ⟨92, 6, 22, 12, 34, 21⟩ ∧
    UtcTimeContent "920722132100Z".toUTF8.toList ⟨92, 7, 22, 13, 21, 0⟩ ∧
    ¬ UtcTimeContent "920520240000Z".toUTF8.toList ⟨92, 5, 20, 24, 0, 0⟩ ∧
    ¬ UtcTimeContent "9207221321Z".toUTF8.toList ⟨92, 7, 22, 13, 21, 0⟩ := by
  simp only [UtcTimeContent, ValidDate]
  decide +kernel

set_option maxRecDepth 2048 in
/-- RFC 8410 section 10.3: the Ed25519 algorithm sequence has no parameters. -/
example :
    Node.encode (.cons (Tag.univ 16) [.prim (Tag.univ 6) [0x2B, 0x65, 0x70]]) =
      [0x30, 0x05, 0x06, 0x03, 0x2B, 0x65, 0x70] ∧
    readLength [0x80] = .error .indefiniteLength ∧
    readLength [0x81, 0x05] = .error .lengthNotMinimal := by
  constructor
  · decide +kernel
  · constructor <;> rfl

end Asn1Spec

end

section

set_option autoImplicit false
namespace Asn1Spec
open Classical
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

end
