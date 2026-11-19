module

public import StructuredFields

@[expose] public section

namespace StructuredFields

private theorem hex_hexChar (n : Nat) (bound : n < 16) :
    hex (hexChar n) = some n ∧ (hexChar n).toNat < 128 := by
  have checked : ∀ i : Fin 16, hex (hexChar i.val) = some i.val ∧
      (hexChar i.val).toNat < 128 := by decide +kernel
  exact checked ⟨n, bound⟩

private theorem asChar_octet (b : UInt8) : (Char.ofNat b.toNat).toNat = b.toNat := by
  have checked : ∀ i : Fin 256, (Char.ofNat i.val).toNat = i.val := by decide +kernel
  exact checked ⟨b.toNat, UInt8.toNat_lt b⟩

private theorem displayEscape_step (b : UInt8) (input : List Char) :
    parseDisplay (displayEscape b ++ input) =
      (parseDisplay input).map (fun (body, tail) => (b :: body, tail)) := by
  let c := Char.ofNat b.toNat
  have bound := UInt8.toNat_lt b
  unfold displayEscape
  change parseDisplay ((if c == '%' || c == '"' || !visible c then _ else _) ++ input) = _
  split
  · have high := (hex_hexChar (b.toNat / 16) (by omega)).1
    have low := (hex_hexChar (b.toNat % 16) (by omega)).1
    have recover : UInt8.ofNat (16 * (b.toNat / 16) + b.toNat % 16) = b := by
      rw [show 16 * (b.toNat / 16) + b.toNat % 16 = b.toNat by omega]
      simp
    simp only [List.cons_append, List.nil_append, parseDisplay.eq_2, high, low]
    change (parseDisplay input).bind
      (fun (body, tail) => some (UInt8.ofNat (16 * (b.toNat / 16) + b.toNat % 16) :: body, tail)) = _
    rw [recover]
    cases parseDisplay input <;> rfl
  · rename_i direct
    have facts : (c ≠ '%' ∧ c ≠ '"') ∧ visible c = true := by simpa using direct
    have recover : UInt8.ofNat c.toNat = b := by simp [c, asChar_octet]
    rw [List.singleton_append, parseDisplay.eq_4 c input facts.1.2
      (fun _ _ _ eq _ => facts.1.1 eq) facts.1.1]
    simp only [facts.2, Bool.not_true, Bool.false_eq_true, ite_false, recover]
    cases parseDisplay input <;> rfl

/-- Decoding the canonical escaped body followed by its closing quote
    recovers the original octets and leaves the suffix unchanged. -/
theorem parseDisplay_roundTrip (value : List UInt8) (tail : List Char) :
    parseDisplay (value.flatMap displayEscape ++ '"' :: tail) = some (value, tail) := by
  induction value with
  | nil => rfl
  | cons b more ih =>
    simp only [List.flatMap_cons, List.append_assoc, displayEscape_step, ih, Option.map_some]

private theorem displayEscape_ascii (b : UInt8) :
    (displayEscape b).all (·.toNat < 128) = true := by
  have bound := UInt8.toNat_lt b
  unfold displayEscape
  dsimp only
  split
  · simp [(hex_hexChar (b.toNat / 16) (by omega)).2,
      (hex_hexChar (b.toNat % 16) (by omega)).2]
  · rename_i direct
    have valid : visible (Char.ofNat b.toNat) = true := by
      cases checked : visible (Char.ofNat b.toNat) with
      | false => exact (direct (by simp [checked])).elim
      | true => rfl
    simp only [visible, Bool.and_eq_true, decide_eq_true_eq] at valid
    simp [show (Char.ofNat b.toNat).toNat < 128 by omega]

theorem displayBody_ascii (value : List UInt8) :
    (value.flatMap displayEscape).all (·.toNat < 128) = true := by
  induction value with
  | nil => rfl
  | cons b more ih => simp [List.all_append, displayEscape_ascii, ih]

/-- Display String serialization and parsing preserve arbitrary Unicode strings. -/
theorem display_prefix_roundTrip (value : String) (wire tail : List Char)
    (encoded : serializeBare (.display value) = some wire) :
    bare (wire ++ tail) = some (.display value, tail) := by
  simp [serializeBare] at encoded
  subst wire
  have utf8 : String.fromUTF8? ⟨value.toByteArray.data⟩ = some value := by
    change String.fromUTF8? value.toByteArray = some value
    simp [String.fromUTF8?, value.isValidUTF8, String.fromUTF8]
  simp [List.append_assoc, bare.eq_2, parseDisplay_roundTrip, utf8]

/-- The whole serialized field also satisfies the required ASCII framing. -/
theorem displayItem_roundTrip (value : String) :
    let field := Field.item ⟨.display value, []⟩
    (serializeBytes field >>= parseBytes .item) = some field := by
  let wire := '%' :: '"' :: value.toUTF8.data.toList.flatMap displayEscape ++ ['"']
  have ascii : wire.all (·.toNat < 128) = true := by
    simp only [wire, List.all_cons, List.all_append, displayBody_ascii]
    decide
  have read := display_prefix_roundTrip value wire [] rfl
  rw [List.append_nil] at read
  simp only [serializeBytes, serialize, serializeItem, serializeBare]
  change parseBytes .item ((wire ++ []).map (fun c : Char => UInt8.ofNat c.toNat)) = _
  rw [List.append_nil]
  simp only [parseBytes, ascii_octet_roundTrip wire ascii, parse, ascii]
  change (do
    let (v, tail) ← item wire
    if (tail.dropWhile sp).isEmpty then some (Field.item v) else none) = _
  simp [item, read, parameters]

end StructuredFields
