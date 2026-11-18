module

public import StructuredFields.ItemRoundTrip

@[expose] public section

namespace StructuredFields

private theorem inner_after_space (fuel : Nat) (entries : List Item) (input : List Char) :
    inner fuel entries (' ' :: input) = inner fuel entries input := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    simp only [inner, List.dropWhile_cons_of_pos (show sp ' ' = true from rfl)]

private theorem inner_wire (items acc : List Item) (parts : List (List Char))
    (encoded : items.mapM serializeItem = some parts) (params : Parameters)
    (parameterWire tail : List Char) (paramsEncoded : serializeParameters params = some parameterWire)
    (boundary : ParameterBoundary tail) (fuel : Nat)
    (fits : (List.intercalate [' '] parts).length < fuel) :
    inner fuel acc (List.intercalate [' '] parts ++ ')' :: parameterWire ++ tail) =
      some ((acc.reverse ++ items, params), tail) := by
  induction items generalizing acc parts fuel with
  | nil =>
    change some [] = some parts at encoded
    cases encoded
    cases fuel with
    | zero => simp at fits
    | succ fuel =>
      have pr := parameters_prefix_roundTrip params parameterWire tail paramsEncoded boundary
      change inner (fuel + 1) acc (')' :: (parameterWire ++ tail)) = _
      simp only [inner, List.dropWhile_cons_of_neg (p := sp) (a := ')') (by decide),
        pr, bind, Option.bind_some, List.append_nil]
  | cons value items ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at encoded
    obtain ⟨wire, written, rest, restWritten, rfl⟩ := encoded
    obtain ⟨c, body, rfl, noSp, _, _, noClose⟩ := serialized_item_opening value wire written
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases rest with
      | nil =>
        have part : (List.intercalate [' '] [c :: body]) = c :: body := by simp
        rw [part] at fits ⊢
        have child := ih (value :: acc) [] restWritten fuel (by
          simp only [List.intercalate_nil, List.length_nil]
          simp only [List.length_cons] at fits
          omega)
        have parseItem := item_prefix_roundTrip value (c :: body)
          (')' :: (parameterWire ++ tail)) written (.inr (.inl rfl))
        simp only [List.append_assoc, List.cons_append] at parseItem ⊢
        rw [inner, List.dropWhile_cons_of_neg (p := sp) (a := c) (by simpa [sp] using noSp)]
        split
        · rename_i eq
          exact (noClose (List.cons.inj eq).1).elim
        · simp only [parseItem]
          simpa [bind, Option.bind_some, List.reverse_cons, List.append_assoc] using child
      | cons r rs =>
        have part : (List.intercalate [' '] ((c :: body) :: r :: rs)) =
            (c :: body) ++ ' ' :: List.intercalate [' '] (r :: rs) := by
          simp only [List.intercalate_cons_cons, List.append_assoc, List.singleton_append]
        rw [part] at fits ⊢
        have child := ih (value :: acc) (r :: rs) restWritten fuel (by
          simp only [List.length_append, List.length_cons] at fits
          omega)
        let remaining := List.intercalate [' '] (r :: rs) ++ ')' :: (parameterWire ++ tail)
        have parseItem := item_prefix_roundTrip value (c :: body)
          (' ' :: remaining) written (.inl rfl)
        simp only [List.append_assoc, List.cons_append] at ⊢
        change inner (fuel + 1) acc (c :: (body ++ ' ' :: remaining)) = _
        rw [inner, List.dropWhile_cons_of_neg (p := sp) (a := c) (by simpa [sp] using noSp)]
        split
        · rename_i eq
          exact (noClose (List.cons.inj eq).1).elim
        · simp only [List.cons_append] at parseItem
          rw [parseItem]
          simp only [bind, Option.bind_some, inner_after_space]
          simpa [remaining, List.reverse_cons, List.append_assoc] using child

theorem member_prefix_roundTrip (value : Member) (wire tail : List Char)
    (encoded : serializeMember value = some wire) (boundary : ParameterBoundary tail) :
    member (wire ++ tail) = some (value, tail) := by
  cases value with
  | item value =>
    change serializeItem value = some wire at encoded
    obtain ⟨c, body, rfl, _, _, noOpen, _⟩ := serialized_item_opening value wire encoded
    simp only [List.cons_append]
    rw [member.eq_2]
    · have read := item_prefix_roundTrip value (c :: body) tail encoded boundary
      simp only [List.cons_append] at read
      simp only [read, bind, Option.bind_some]
    · intro more eq
      exact noOpen (List.cons.inj eq).1
  | inner values params =>
    simp only [serializeMember, bind, Option.bind_eq_some_iff, Option.some.injEq] at encoded
    obtain ⟨parts, partsEncoded, parameters, paramsEncoded, rfl⟩ := encoded
    simp only [List.append_assoc, List.cons_append, member.eq_1]
    have parseInner := inner_wire values [] parts partsEncoded params parameters tail paramsEncoded
      boundary ((List.intercalate [' '] parts ++ ')' :: (parameters ++ tail)).length + 1)
      (by simp only [List.length_append, List.length_cons]; omega)
    simp only [List.append_assoc, List.cons_append, List.reverse_nil, List.nil_append] at parseInner
    simp only [parseInner, bind, Option.bind_some]

private theorem encoded_parts_ascii {α : Type} (emit : α → Option (List Char))
    (ascii : ∀ value wire, emit value = some wire → wire.all (·.toNat < 128) = true)
    (values : List α) (parts : List (List Char)) (encoded : values.mapM emit = some parts) :
    ∀ wire ∈ parts, wire.all (·.toNat < 128) = true := by
  induction values generalizing parts with
  | nil =>
    change some [] = some parts at encoded
    cases encoded
    simp
  | cons value more ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at encoded
    obtain ⟨head, headEncoded, tail, tailEncoded, rfl⟩ := encoded
    intro wire member
    rcases List.mem_cons.mp member with rfl | later
    · exact ascii value _ headEncoded
    · exact ih tail tailEncoded wire later

private theorem intercalate_ascii (sep : List Char) (parts : List (List Char))
    (separator : sep.all (·.toNat < 128) = true)
    (ascii : ∀ wire ∈ parts, wire.all (·.toNat < 128) = true) :
    (sep.intercalate parts).all (·.toNat < 128) = true := by
  induction parts with
  | nil => rfl
  | cons first parts ih =>
    have head := ascii first (by simp)
    cases parts with
    | nil => simpa using head
    | cons second more =>
      simp only [List.intercalate_cons_cons, List.all_append, head, separator, Bool.true_and]
      exact ih (fun wire member => ascii wire (by simp [member]))

theorem serializeMember_ascii (value : Member) (wire : List Char)
    (encoded : serializeMember value = some wire) : wire.all (·.toNat < 128) = true := by
  cases value with
  | item value => exact serializeItem_ascii value wire encoded
  | inner values params =>
    simp only [serializeMember, bind, Option.bind_eq_some_iff, Option.some.injEq] at encoded
    obtain ⟨parts, partsEncoded, parameters, paramsEncoded, rfl⟩ := encoded
    have items := encoded_parts_ascii _ serializeItem_ascii values parts partsEncoded
    have chars := intercalate_ascii [' '] parts rfl items
    simp only [List.all_cons, List.all_append, chars, serializeParameters_ascii _ _ paramsEncoded]
    rfl

private theorem serialized_member_opening (value : Member) (wire : List Char)
    (encoded : serializeMember value = some wire) :
    ∃ c rest, wire = c :: rest ∧ ows c = false := by
  cases value with
  | item value =>
    obtain ⟨c, rest, eq, sp, ht, _, _⟩ := serialized_item_opening value wire encoded
    exact ⟨c, rest, eq, by simp [ows, StructuredFields.sp, sp, ht]⟩
  | inner values params =>
    simp only [serializeMember, bind, Option.bind_eq_some_iff, Option.some.injEq] at encoded
    obtain ⟨parts, _, parameters, _, rfl⟩ := encoded
    exact ⟨'(', ([' '].intercalate parts ++ ')' :: parameters), rfl, rfl⟩

private theorem mapM_nil_values {α β : Type} (f : α → Option β) (values : List α)
    (encoded : values.mapM f = some []) : values = [] := by
  cases values with
  | nil => rfl
  | cons value rest =>
    simp [List.mapM_cons, bind, Option.bind_eq_some_iff] at encoded

private theorem comma_start {α : Type} (emit : α → Option (List Char)) (items : List α)
    (first : List Char) (later : List (List Char)) (serialized : items.mapM emit = some (first :: later))
    (opening : ∀ value wire, emit value = some wire → ∃ c rest, wire = c :: rest ∧ ows c = false) :
    ∃ c rest, ([',', ' '].intercalate (first :: later)) = c :: rest ∧ ows c = false := by
  cases items with
  | nil => cases serialized
  | cons value items =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
      List.cons.injEq] at serialized
    obtain ⟨wire, encoded, _, _, rfl, _⟩ := serialized
    obtain ⟨c, rest, rfl, clean⟩ := opening value wire encoded
    cases later with
    | nil => exact ⟨c, rest, by simp, clean⟩
    | cons next later =>
      refine ⟨c, rest ++ [',', ' '] ++ ([',', ' '].intercalate (next :: later)), ?_, clean⟩
      simp only [List.intercalate_cons_cons, List.cons_append]

private theorem comma_wire {α σ : Type} (read : Parser α) (emit : α → Option (List Char))
    (insert : σ → α → σ)
    (parse : ∀ value wire tail, emit value = some wire → ParameterBoundary tail →
      read (wire ++ tail) = some (value, tail))
    (opening : ∀ value wire, emit value = some wire → ∃ c rest, wire = c :: rest ∧ ows c = false)
    (values : List α) (acc : σ) (parts : List (List Char)) (encoded : values.mapM emit = some parts)
    (nonempty : parts ≠ []) (fuel : Nat) (fits : ([',', ' '].intercalate parts).length < fuel) :
    commaSeparated read insert fuel acc ([',', ' '].intercalate parts) =
      some (values.foldl insert acc) := by
  induction values generalizing acc parts fuel with
  | nil =>
    change some [] = some parts at encoded
    cases encoded
    contradiction
  | cons value values ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at encoded
    obtain ⟨wire, written, rest, restWritten, rfl⟩ := encoded
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases rest with
      | nil =>
        have eq := mapM_nil_values emit values restWritten
        subst values
        have parsed := parse value wire [] written trivial
        simp only [List.append_nil] at parsed
        simp [commaSeparated, parsed]
      | cons next later =>
        let more := [',', ' '].intercalate (next :: later)
        have partition : ([',', ' '].intercalate (wire :: next :: later)) =
            wire ++ ',' :: ' ' :: more := by
          simp only [more, List.intercalate_cons_cons, List.append_assoc, List.cons_append,
            List.nil_append]
        rw [partition] at fits ⊢
        have child := ih (insert acc value) (next :: later) restWritten (by simp) fuel (by
          change more.length < fuel
          simp only [List.length_append, List.length_cons] at fits
          omega)
        have parsed := parse value wire (',' :: ' ' :: more) written (.inr (.inr rfl))
        obtain ⟨c, body, opener, clean⟩ := comma_start emit values next later restWritten opening
        have trim : more.dropWhile ows = more := by
          change (([',', ' '].intercalate (next :: later)).dropWhile ows) = _
          rw [opener, List.dropWhile_cons_of_neg (by simp [clean] : ¬ows c = true)]
          exact opener.symm
        simp only [commaSeparated, parsed, bind, Option.bind_some,
          List.dropWhile_cons_of_neg (show ¬ows ',' = true by decide),
          List.dropWhile_cons_of_pos (show ows ' ' = true from rfl), trim, List.foldl_cons]
        exact child

private theorem fold_prepend (acc : List α) (values : List α) :
    (values.foldl (fun old value => value :: old) acc).reverse = acc.reverse ++ values := by
  induction values generalizing acc with
  | nil => simp
  | cons value more ih => simp [List.reverse_cons, List.append_assoc]

/-- Canonical List serialization preserves the ordered members including Inner Lists. -/
theorem list_roundTrip (values : List Member) (wire : List UInt8)
    (encoded : serializeBytes (.list values) = some wire) :
    parseBytes .list wire = some (.list values) := by
  simp only [serializeBytes, serialize] at encoded
  obtain ⟨chars, written, rfl⟩ := Option.map_eq_some_iff.mp encoded
  obtain ⟨parts, partsWritten, rfl⟩ := Option.map_eq_some_iff.mp written
  cases parts with
  | nil =>
    have eq := mapM_nil_values serializeMember values partsWritten
    subst values
    rfl
  | cons first later =>
    let chars := [',', ' '].intercalate (first :: later)
    have valid := intercalate_ascii [',', ' '] (first :: later) rfl
      (encoded_parts_ascii _ serializeMember_ascii values _ partsWritten)
    have built := comma_wire member serializeMember (fun acc value => value :: acc)
      member_prefix_roundTrip serialized_member_opening values [] (first :: later) partsWritten
      (by simp) (chars.length + 1) (by omega : chars.length < chars.length + 1)
    have checked : (List.reverse <$> commaSeparated member (fun acc value => value :: acc)
        (chars.length + 1) [] chars) = some values := by
      change commaSeparated member (fun acc value => value :: acc) (chars.length + 1) [] chars = _ at built
      rw [built]
      change some (List.reverse (values.foldl (fun acc value => value :: acc) [])) = some values
      simp only [fold_prepend, List.reverse_nil, List.nil_append]
    obtain ⟨c, rest, opener, clean⟩ :=
      comma_start serializeMember values first later partsWritten serialized_member_opening
    have hsp : sp c = false := by
      simp only [ows, Bool.or_eq_false_iff] at clean
      exact clean.1
    change parseBytes .list (chars.map (fun c : Char => UInt8.ofNat c.toNat)) = _
    change (chars.all fun c => c.toNat < 128) = true at valid
    rw [parseBytes, ascii_octet_roundTrip chars valid]
    change parse .list chars = _
    unfold parse
    change chars = c :: rest at opener
    rw [valid, opener]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false,
      List.dropWhile_cons_of_neg (by simp [hsp] : ¬sp c = true)]
    rw [opener] at checked
    rw [checked]
    rfl

private theorem serializeKey_opening (name wire : List Char) (encoded : serializeKey name = some wire) :
    ∃ c rest, wire = c :: rest ∧ ows c = false := by
  cases name with
  | nil => simp [serializeKey] at encoded
  | cons c rest =>
    simp only [serializeKey] at encoded
    split at encoded
    · rename_i valid
      simp only [Option.some.injEq] at encoded
      subst wire
      have start : keyStart c = true := (by simpa only [Bool.and_eq_true] using valid :
        keyStart c = true ∧ rest.all keyChar = true).1
      have space : c ≠ ' ' := by
        intro eq
        subst c
        contradiction
      have tab : c ≠ '\t' := by
        intro eq
        subst c
        contradiction
      exact ⟨c, rest, rfl, by simp [ows, sp, space, tab]⟩
    · contradiction

private theorem serialized_entry_opening (value : Key × Member) (wire : List Char)
    (encoded : serializeEntry value = some wire) :
    ∃ c rest, wire = c :: rest ∧ ows c = false := by
  unfold serializeEntry at encoded
  simp only [bind, Option.bind_eq_some_iff] at encoded
  obtain ⟨name, keyEncoded, entryEncoded⟩ := encoded
  obtain ⟨c, rest, rfl, clean⟩ := serializeKey_opening value.1 name keyEncoded
  split at entryEncoded <;> {
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at entryEncoded
    obtain ⟨body, _, rfl⟩ := entryEncoded
    exact ⟨c, _, rfl, clean⟩ }

private theorem serializeEntry_ascii (value : Key × Member) (wire : List Char)
    (encoded : serializeEntry value = some wire) : wire.all (·.toNat < 128) = true := by
  unfold serializeEntry at encoded
  simp only [bind, Option.bind_eq_some_iff] at encoded
  obtain ⟨name, keyEncoded, entryEncoded⟩ := encoded
  have chars := serializeKey_ascii _ _ keyEncoded
  split at entryEncoded
  · simp only [Option.bind_eq_some_iff, Option.some.injEq] at entryEncoded
    obtain ⟨body, paramsEncoded, rfl⟩ := entryEncoded
    simp only [List.all_append, chars, serializeParameters_ascii _ _ paramsEncoded, Bool.and_self]
  · simp only [Option.bind_eq_some_iff, Option.some.injEq] at entryEncoded
    obtain ⟨body, memberEncoded, rfl⟩ := entryEncoded
    simp only [List.all_append, List.all_cons, chars, serializeMember_ascii _ _ memberEncoded]
    rfl

private theorem parameter_tail_key_stop (entries : Parameters) (wire tail : List Char)
    (encoded : serializeParameters entries = some wire) (boundary : ParameterBoundary tail) :
    ((wire ++ tail).head?.map keyChar).getD false = false ∧
      ((wire ++ tail).head?.map (· == '=')).getD false = false := by
  unfold serializeParameters at encoded
  split at encoded
  · obtain ⟨parts, partsEncoded, rfl⟩ := Option.map_eq_some_iff.mp encoded
    cases parts with
    | nil =>
      cases tail with
      | nil => exact ⟨rfl, rfl⟩
      | cons c rest =>
        rcases boundary with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
    | cons first remaining =>
      cases entries with
      | nil => cases partsEncoded
      | cons parameter entries =>
        simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
          List.cons.injEq] at partsEncoded
        obtain ⟨body, bodyEncoded, _, _, rfl, _⟩ := partsEncoded
        obtain ⟨_, rfl⟩ := parameter_wire_start parameter body bodyEncoded
        exact ⟨rfl, rfl⟩
  · contradiction

theorem entry_prefix_roundTrip (value : Key × Member) (wire tail : List Char)
    (encoded : serializeEntry value = some wire) (boundary : ParameterBoundary tail) :
    entry (wire ++ tail) = some (value, tail) := by
  unfold serializeEntry at encoded
  simp only [bind, Option.bind_eq_some_iff] at encoded
  obtain ⟨name, keyEncoded, entryEncoded⟩ := encoded
  split at entryEncoded
  · rename_i _ _ memberEq
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at entryEncoded
    obtain ⟨parameters, paramsEncoded, rfl⟩ := entryEncoded
    have stop := parameter_tail_key_stop _ parameters tail paramsEncoded boundary
    have keyRead := (key_prefix_roundTrip _ _ _ keyEncoded stop.1).1
    have paramsRead := parameters_prefix_roundTrip _ _ tail paramsEncoded boundary
    simp only [List.append_assoc, entry, keyRead, bind, Option.bind_some]
    generalize rest : parameters ++ tail = input at stop paramsRead ⊢
    split
    · first | contradiction | (exfalso; simpa using stop.2)
    · simp only [paramsRead, Option.bind_some]
      rw [← memberEq]
  · simp only [Option.bind_eq_some_iff, Option.some.injEq] at entryEncoded
    obtain ⟨memberWire, memberEncoded, rfl⟩ := entryEncoded
    have keyRead := (key_prefix_roundTrip value.1 name ('=' :: (memberWire ++ tail)) keyEncoded rfl).1
    have memberRead := member_prefix_roundTrip _ _ tail memberEncoded boundary
    simp only [List.append_assoc, List.cons_append, entry, keyRead, memberRead, bind, Option.bind_some]

private theorem fold_distinct_entries {α : Type} (acc entries : List (Key × α))
    (unique : ((acc ++ entries).map Prod.fst).Nodup) :
    entries.foldl (fun acc pair => put pair.1 pair.2 acc) acc = acc ++ entries := by
  induction entries generalizing acc with
  | nil => simp
  | cons pair entries ih =>
    obtain ⟨name, value⟩ := pair
    have absent : name ∉ acc.map Prod.fst := by
      rw [List.map_append, List.map_cons] at unique
      exact fun here => (List.nodup_append.mp unique).2.2 name here name (by simp) rfl
    simp only [List.foldl_cons, put_append_of_fresh name value acc absent]
    simpa [List.append_assoc] using ih (acc ++ [(name, value)]) (by
      simpa [List.append_assoc] using unique)

/-- Canonical Dictionary serialization preserves insertion order and values. -/
theorem dictionary_roundTrip (entries : OrderedMap Member) (wire : List UInt8)
    (encoded : serializeBytes (.dictionary entries) = some wire) :
    parseBytes .dictionary wire = some (.dictionary entries) := by
  simp only [serializeBytes, serialize] at encoded
  obtain ⟨chars, written, rfl⟩ := Option.map_eq_some_iff.mp encoded
  split at written
  · rename_i unique
    obtain ⟨parts, partsWritten, rfl⟩ := Option.map_eq_some_iff.mp written
    cases parts with
    | nil =>
      have eq := mapM_nil_values serializeEntry entries partsWritten
      subst entries
      rfl
    | cons first later =>
      let chars := [',', ' '].intercalate (first :: later)
      have valid := intercalate_ascii [',', ' '] (first :: later) rfl
        (encoded_parts_ascii _ serializeEntry_ascii entries _ partsWritten)
      have built := comma_wire entry serializeEntry (fun acc pair => put pair.1 pair.2 acc)
        entry_prefix_roundTrip serialized_entry_opening entries [] (first :: later) partsWritten
        (by simp) (chars.length + 1) (by omega : chars.length < chars.length + 1)
      rw [fold_distinct_entries _ _ (by simpa [uniqueKeys] using unique), List.nil_append] at built
      obtain ⟨c, rest, opener, clean⟩ :=
        comma_start serializeEntry entries first later partsWritten serialized_entry_opening
      have hsp : sp c = false := by
        simp only [ows, Bool.or_eq_false_iff] at clean
        exact clean.1
      change parseBytes .dictionary (chars.map (fun c : Char => UInt8.ofNat c.toNat)) = _
      change (chars.all fun c => c.toNat < 128) = true at valid
      rw [parseBytes, ascii_octet_roundTrip chars valid]
      change parse .dictionary chars = _
      unfold parse
      change chars = c :: rest at opener
      rw [valid, opener]
      simp only [Bool.not_true, Bool.false_eq_true, ite_false,
        List.dropWhile_cons_of_neg (by simp [hsp] : ¬sp c = true)]
      change commaSeparated entry (fun acc pair => put pair.1 pair.2 acc) (chars.length + 1) [] chars = _ at built
      rw [opener] at built
      rw [built]
      rfl
  · contradiction

/-- Every canonical RFC 9651 field reads back to the same data model value. -/
theorem field_roundTrip (value : Field) (wire : List UInt8)
    (encoded : serializeBytes value = some wire) :
    parseBytes (Kind.ofField value) wire = some value := by
  cases value with
  | item value => exact item_roundTrip value wire encoded
  | list values => exact list_roundTrip values wire encoded
  | dictionary entries => exact dictionary_roundTrip entries wire encoded

end StructuredFields
