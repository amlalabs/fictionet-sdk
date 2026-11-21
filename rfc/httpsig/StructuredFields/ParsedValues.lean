module

public import StructuredFields.Collections

@[expose] public section

namespace StructuredFields

/- States no RFC rule: proof helper: a value the serializer accepts. -/
private def Encodable {α : Type} (emit : α → Option (List Char)) (value : α) : Prop :=
  ∃ wire, emit value = some wire

private theorem scan_matches {test : Char → Bool} {input matched tail : List Char}
    (scanned : Scan test input matched tail) : matched.all test = true := by
  induction scanned <;> simp_all

private theorem word_valid (start next : Char → Bool) (input matched tail : List Char)
    (parsed : word start next input = some (matched, tail)) :
    ∃ c rest, matched = c :: rest ∧ start c = true ∧ rest.all next = true := by
  cases input with
  | nil => simp [word] at parsed
  | cons c more =>
    cases valid : start c with
    | false => simp [word, valid] at parsed
    | true =>
      have scanned := scan_matches (takeWhile_sound next more)
      simp [word, valid] at parsed
      exact ⟨c, (takeWhile next more).1, parsed.1.symm, valid, scanned⟩

private theorem key_encodable (input : List Char) (name : Key) (tail : List Char)
    (parsed : key input = some (name, tail)) : Encodable serializeKey name := by
  obtain ⟨c, more, rfl, start, next⟩ := word_valid keyStart keyChar input name tail parsed
  exact ⟨c :: more, by simp [serializeKey, start, next]⟩

private theorem parseString_visible (input body tail : List Char)
    (parsed : parseString input = some (body, tail)) : body.all visible = true := by
  fun_induction parseString input generalizing body tail <;> simp_all [Option.bind_eq_some_iff]
  case case3 c rest valid ih =>
    obtain ⟨inside, read, rfl, rfl⟩ := parsed
    have printable : visible c = true := by
      by_cases quote : c = '"'
      · rw [quote]; rfl
      · rw [valid quote]; rfl
    intro char mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact printable
    · exact ih _ _ read char later
  case case6 c rest valid ih =>
    obtain ⟨inside, read, rfl, rfl⟩ := parsed
    intro char mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact valid
    · exact ih _ _ read char later

private theorem number_encodable (input : List Char) (value : Bare) (tail : List Char)
    (parsed : number input = some (value, tail)) : Encodable serializeBare value := by
  have shape : (∃ n, value = .decimal n) ∨ (∃ n, value = .integer n) := by
    unfold number at parsed
    split at parsed
    split at parsed
    split at parsed
    · contradiction
    unfold numberTail at parsed
    split at parsed <;> dsimp at parsed <;> split at parsed <;> simp_all
    all_goals obtain ⟨rfl, _⟩ := parsed; simp
  rcases shape with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · exact ⟨_, by simp [serializeBare, serializeDecimal, decimal_parse_bound parsed]; rfl⟩
  · exact ⟨_, by simp [serializeBare, serializeInteger, integer_parse_bound parsed]; rfl⟩

theorem bare_parse_serializable (input : List Char) (value : Bare) (tail : List Char)
    (parsed : bare input = some (value, tail)) : ∃ wire, serializeBare value = some wire := by
  unfold bare at parsed
  split at parsed
  · dsimp at parsed
    simp only [Option.bind_eq_some_iff, Prod.exists, Option.some.injEq, Prod.mk.injEq] at parsed
    obtain ⟨body, remaining, read, rfl, rfl⟩ := parsed
    exact ⟨_, by simp [serializeBare, parseString_visible _ body remaining read]; rfl⟩
  · simp only [bind, Option.bind_eq_some_iff, Prod.exists, Option.some.injEq, Prod.mk.injEq] at parsed
    obtain ⟨bytes, remaining, body, text, decoded, rfl, rfl⟩ := parsed
    exact ⟨_, rfl⟩
  · split at parsed
    · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at parsed
      obtain ⟨bytes, read, rfl, rfl⟩ := parsed
      exact ⟨_, rfl⟩
    · contradiction
  · simp only [Option.some.injEq, Prod.mk.injEq] at parsed
    obtain ⟨rfl, rfl⟩ := parsed
    exact ⟨_, rfl⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at parsed
    obtain ⟨rfl, rfl⟩ := parsed
    exact ⟨_, rfl⟩
  · simp only [bind, Option.bind_eq_some_iff] at parsed
    obtain ⟨⟨numberValue, remaining⟩, num, read⟩ := parsed
    split at read
    · rename_i _ _ _ numberEq
      rw [numberEq] at num
      simp only [Option.some.injEq, Prod.mk.injEq] at read
      obtain ⟨rfl, rfl⟩ := read
      exact ⟨_, by simp [serializeBare, serializeInteger, integer_parse_bound num]; rfl⟩
    · contradiction
  · split at parsed
    · exact number_encodable _ value tail parsed
    · simp only [bind, Option.bind_eq_some_iff, Prod.exists, Option.some.injEq, Prod.mk.injEq] at parsed
      obtain ⟨word, remaining, read, rfl, rfl⟩ := parsed
      obtain ⟨first, more, rfl, start, next⟩ := word_valid tokenStart tokenChar _ word remaining read
      exact ⟨first :: more, by simp [serializeBare, start, next]⟩
  · contradiction

private theorem mapM_encodable {α : Type} (emit : α → Option (List Char))
    (values : List α) (valid : ∀ value ∈ values, Encodable emit value) :
    ∃ parts, values.mapM emit = some parts := by
  induction values with
  | nil => exact ⟨[], rfl⟩
  | cons value more ih =>
    obtain ⟨first, wroteFirst⟩ := valid value (by simp)
    obtain ⟨rest, wroteRest⟩ := ih (fun child mem => valid child (by simp [mem]))
    exact ⟨first :: rest, by simp [List.mapM_cons, wroteFirst, wroteRest]⟩

/- States no RFC rule: proof helper: an ordered map the serializer accepts. -/
private def MapEncodable {α : Type} (emit : Key × α → Option (List Char))
    (entries : OrderedMap α) : Prop :=
  (entries.map Prod.fst).Nodup ∧ ∀ entry ∈ entries, Encodable emit entry

private theorem map_put_encodable {α : Type} (emit : Key × α → Option (List Char))
    (entries : OrderedMap α) (name : Key) (value : α)
    (old : MapEncodable emit entries) (newValue : Encodable emit (name, value)) :
    MapEncodable emit (put name value entries) := by
  constructor
  · rw [put_keys]
    split
    · exact old.1
    · rename_i absent
      rw [List.nodup_append]
      exact ⟨old.1, by simp, by
        intro key inOld other inNew
        simp only [List.mem_singleton] at inNew
        subst other
        intro h
        exact absent (h ▸ inOld)⟩
  · have oldEntries := old.2
    clear old
    induction entries with
    | nil => simpa [put]
    | cons entry rest ih =>
      by_cases replaced : entry.1 = name
      · simp only [put, replaced, ite_true]
        intro member mem
        rcases List.mem_cons.mp mem with rfl | later
        · exact newValue
        · exact oldEntries member (List.mem_cons_of_mem _ later)
      · have tail := ih (fun member mem => oldEntries member (by simp [mem]))
        simp only [put, ite_eq_right replaced]
        intro member mem
        rcases List.mem_cons.mp mem with rfl | later
        · exact oldEntries member (by simp)
        · exact tail member later

private theorem parameter_value_encodable (input : List Char) (value : Bare) (tail : List Char)
    (parsed : parameterValue input = some (value, tail)) : Encodable serializeBare value := by
  unfold parameterValue at parsed
  split at parsed
  · exact bare_parse_serializable _ _ _ parsed
  · simp only [Option.some.injEq, Prod.mk.injEq] at parsed
    obtain ⟨rfl, rfl⟩ := parsed
    exact ⟨_, rfl⟩

private theorem parameter_encodable (name : Key) (value : Bare)
    (keyValid : Encodable serializeKey name) (valueValid : Encodable serializeBare value) :
    Encodable serializeParameter (name, value) := by
  obtain ⟨keyWire, keyEncoded⟩ := keyValid
  obtain ⟨valueWire, valueEncoded⟩ := valueValid
  unfold Encodable
  by_cases h : value = .boolean true
  · subst value
    exact ⟨';' :: keyWire, by simp [serializeParameter, keyEncoded]⟩
  · refine ⟨';' :: keyWire ++ '=' :: valueWire, ?_⟩
    simp [serializeParameter, keyEncoded, valueEncoded]

private theorem parameters_valid (fuel : Nat) (entries : Parameters) (input : List Char)
    (initial : MapEncodable serializeParameter entries) (value : Parameters) (tail : List Char)
    (parsed : parameters fuel entries input = some (value, tail)) :
    MapEncodable serializeParameter value := by
  induction fuel generalizing entries input with
  | zero => simp [parameters] at parsed
  | succ fuel ih =>
    unfold parameters at parsed
    split at parsed
    · contradiction
    · rename_i nextFuel rest fuelEq
      have eq : fuel = nextFuel := Nat.succ.inj fuelEq
      subst nextFuel
      simp only [bind, Option.bind_eq_some_iff, Prod.exists] at parsed
      obtain ⟨name, rest, readKey, param, remaining, readParam, readMore⟩ := parsed
      exact ih _ _ (map_put_encodable _ _ _ _ initial (parameter_encodable name param
        (key_encodable _ name rest readKey) (parameter_value_encodable rest param remaining readParam))) readMore
    · simp only [Option.some.injEq, Prod.mk.injEq] at parsed
      exact parsed.1 ▸ initial

private theorem params_valid_to_encodable (entries : Parameters)
    (valid : MapEncodable serializeParameter entries) : Encodable serializeParameters entries := by
  have unique : uniqueKeys entries = true := by simpa [uniqueKeys] using valid.1
  obtain ⟨parts, partsEncoded⟩ := mapM_encodable serializeParameter entries valid.2
  exact ⟨parts.flatten, by simp [serializeParameters, unique, partsEncoded]⟩

private theorem item_encodable (input : List Char) (value : Item) (tail : List Char)
    (parsed : item input = some (value, tail)) : Encodable serializeItem value := by
  simp only [item, bind, Option.bind_eq_some_iff, Prod.exists, Option.some.injEq, Prod.mk.injEq] at parsed
  obtain ⟨bare, rest, bareParsed, ps, _, paramsParsed, rfl, rfl⟩ := parsed
  obtain ⟨body, bodyEncoded⟩ := bare_parse_serializable _ _ _ bareParsed
  obtain ⟨encodedParams, paramsEncoded⟩ := params_valid_to_encodable ps
    (parameters_valid _ [] _ (by simp [MapEncodable]) _ _ paramsParsed)
  exact ⟨body ++ encodedParams, by simp [serializeItem, bodyEncoded, paramsEncoded]⟩

private theorem inner_encodable (fuel : Nat) (acc : List Item) (input : List Char)
    (initial : ∀ value ∈ acc, Encodable serializeItem value)
    (values : List Item) (params : Parameters) (tail : List Char)
    (parsed : inner fuel acc input = some ((values, params), tail)) :
    Encodable serializeMember (.inner values params) := by
  induction fuel generalizing acc input with
  | zero => simp [inner] at parsed
  | succ fuel ih =>
    simp only [inner] at parsed
    split at parsed
    · simp only [bind, Option.bind_eq_some_iff, Prod.exists, Option.some.injEq, Prod.mk.injEq] at parsed
      obtain ⟨ps, _, paramsParsed, ⟨rfl, rfl⟩, rfl⟩ := parsed
      obtain ⟨parts, partsEncoded⟩ := mapM_encodable serializeItem acc.reverse (by simpa using initial)
      obtain ⟨psWire, psEncoded⟩ := params_valid_to_encodable ps
        (parameters_valid _ [] _ (by simp [MapEncodable]) _ _ paramsParsed)
      exact ⟨'(' :: List.intercalate [' '] parts ++ ')' :: psWire,
        by simp [serializeMember, partsEncoded, psEncoded]⟩
    · simp only [bind, Option.bind_eq_some_iff, Prod.exists] at parsed
      obtain ⟨first, rest, itemParsed, moreParsed⟩ := parsed
      have child : ∀ value ∈ first :: acc, Encodable serializeItem value := by
        intro value mem
        rcases List.mem_cons.mp mem with rfl | later
        · exact item_encodable _ value rest itemParsed
        · exact initial value later
      split at moreParsed
      · exact ih _ _ child moreParsed
      · exact ih _ _ child moreParsed
      · contradiction

private theorem member_encodable (input : List Char) (value : Member) (tail : List Char)
    (parsed : member input = some (value, tail)) : Encodable serializeMember value := by
  unfold member at parsed
  split at parsed
  · simp only [bind, Option.bind_eq_some_iff, Prod.exists, Option.some.injEq, Prod.mk.injEq] at parsed
    obtain ⟨values, params, _, children, rfl, rfl⟩ := parsed
    exact inner_encodable _ [] _ (by simp) values params _ children
  · simp only [bind, Option.bind_eq_some_iff, Prod.exists, Option.some.injEq, Prod.mk.injEq] at parsed
    obtain ⟨value, _, itemParsed, rfl, rfl⟩ := parsed
    exact item_encodable _ value _ itemParsed

private theorem entry_encodable (input : List Char) (value : Key × Member) (tail : List Char)
    (parsed : entry input = some (value, tail)) : Encodable serializeEntry value := by
  unfold entry at parsed
  simp only [bind, Option.bind_eq_some_iff, Prod.exists] at parsed
  obtain ⟨name, rest, keyParsed, body⟩ := parsed
  obtain ⟨nameWire, nameEncoded⟩ := key_encodable input name rest keyParsed
  split at body
  · simp only [Option.bind_eq_some_iff, Prod.exists, Option.some.injEq, Prod.mk.injEq] at body
    obtain ⟨value, _, memberParsed, rfl, rfl⟩ := body
    obtain ⟨wire, memberEncoded⟩ := member_encodable _ value _ memberParsed
    unfold Encodable serializeEntry
    simp only [nameEncoded, bind, Option.bind_some]
    split
    · simp only [serializeMember, serializeItem, serializeBare, bind, Option.bind_some,
        Option.bind_eq_some_iff, Option.some.injEq] at memberEncoded
      obtain ⟨ps, psEncoded, _⟩ := memberEncoded
      exact ⟨nameWire ++ ps, by simp [psEncoded]⟩
    · exact ⟨nameWire ++ '=' :: wire, by simp [memberEncoded]⟩
  · simp only [Option.bind_eq_some_iff, Prod.exists, Option.some.injEq, Prod.mk.injEq] at body
    obtain ⟨params, _, paramsParsed, rfl, rfl⟩ := body
    obtain ⟨ps, psEncoded⟩ := params_valid_to_encodable params
      (parameters_valid _ [] _ (by simp [MapEncodable]) _ _ paramsParsed)
    exact ⟨nameWire ++ ps, by simp [serializeEntry, nameEncoded, psEncoded]⟩

private theorem comma_valid {α σ : Type} (read : Parser α) (emit : α → Option (List Char))
    (insert : σ → α → σ) (valid : σ → Prop)
    (readValid : ∀ input value suffix, read input = some (value, suffix) → Encodable emit value)
    (insertValid : ∀ acc value, valid acc → Encodable emit value → valid (insert acc value))
    (fuel : Nat) (acc : σ) (input : List Char) (result : σ)
    (initial : valid acc) (parsed : commaSeparated read insert fuel acc input = some result) :
    valid result := by
  induction fuel generalizing acc input with
  | zero => simp [commaSeparated] at parsed
  | succ fuel ih =>
    simp only [commaSeparated, bind, Option.bind_eq_some_iff, Prod.exists] at parsed
    obtain ⟨value, rest, parsedValue, tail⟩ := parsed
    have entries := insertValid acc value initial (readValid input value rest parsedValue)
    split at tail
    · exact (Option.some.inj tail) ▸ entries
    · exact ih _ _ entries tail
    · contradiction

private theorem field_parse_encodable (kind : Kind) (input : List Char) (value : Field)
    (parsed : parse kind input = some value) :
    Encodable serialize value ∧ Kind.ofField value = kind := by
  unfold parse at parsed
  split at parsed
  · contradiction
  · dsimp at parsed
    split at parsed
    · simp only [Option.bind_eq_some_iff, Prod.exists] at parsed
      obtain ⟨itemValue, suffix, read, rest⟩ := parsed
      split at rest
      · obtain rfl := Option.some.inj rest
        exact ⟨item_encodable _ _ _ read, rfl⟩
      · contradiction
    · obtain rfl := Option.some.inj parsed
      exact ⟨⟨[], rfl⟩, rfl⟩
    · obtain rfl := Option.some.inj parsed
      exact ⟨⟨[], rfl⟩, rfl⟩
    · obtain ⟨reversed, reversedOk, rfl⟩ := Option.map_eq_some_iff.mp parsed
      obtain ⟨valuesRev, encoded, rfl⟩ := Option.map_eq_some_iff.mp reversedOk
      have valid : ∀ v ∈ valuesRev, Encodable serializeMember v :=
        comma_valid member serializeMember (fun items item => item :: items)
          (fun values => ∀ v ∈ values, Encodable serializeMember v) member_encodable
          (by intro acc val valid h next mem; rcases List.mem_cons.mp mem with rfl | m; exact h; exact valid _ m)
          _ [] _ _ (by simp) encoded
      obtain ⟨parts, written⟩ := mapM_encodable serializeMember valuesRev.reverse (by simpa using valid)
      exact ⟨⟨List.intercalate [',', ' '] parts, by simp [serialize, written]⟩, rfl⟩
    · obtain ⟨entries, entriesOk, rfl⟩ := Option.map_eq_some_iff.mp parsed
      have valid : MapEncodable serializeEntry entries :=
        comma_valid entry serializeEntry (fun acc item => put item.1 item.2 acc)
          (MapEncodable serializeEntry) entry_encodable
          (fun acc value old next => map_put_encodable _ acc value.1 value.2 old next)
          _ [] _ _ (by simp [MapEncodable]) entriesOk
      obtain ⟨parts, partsEncoded⟩ := mapM_encodable serializeEntry entries valid.2
      have unique : uniqueKeys entries = true := by simpa [uniqueKeys] using valid.1
      exact ⟨⟨List.intercalate [',', ' '] parts, by simp [serialize, unique, partsEncoded]⟩, rfl⟩

/-- The parsed value has the selected top-level kind and admits canonical emission. -/
theorem parsed_field_serializes (kind : Kind) (input : List Char) (value : Field)
    (parsed : parse kind input = some value) :
    Kind.ofField value = kind ∧ ∃ wire, serialize value = some wire := by
  obtain ⟨⟨wire, encoded⟩, kindEq⟩ := field_parse_encodable kind input value parsed
  exact ⟨kindEq, wire, encoded⟩

/-- A successfully parsed field always has a canonical serialization which
    reparses to the same value using the original top-level field kind. -/
theorem parsed_value_roundTrip (kind : Kind) (wire : List UInt8) (value : Field)
    (parsed : parseBytes kind wire = some value) :
    ∃ canonical, serializeBytes value = some canonical ∧ parseBytes kind canonical = some value := by
  obtain ⟨kindEq, chars, written⟩ := parsed_field_serializes kind _ value parsed
  have encoded := show serializeBytes value = some (chars.map fun c => UInt8.ofNat c.toNat) by
    simp [serializeBytes, written]
  exact ⟨_, encoded, kindEq ▸ field_roundTrip value _ encoded⟩

end StructuredFields
