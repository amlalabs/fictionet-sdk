module

public import StructuredFields.Bare

@[expose] public section

namespace StructuredFields

/- States no RFC rule: proof helper: a suffix that can follow Parameters in serialized output. -/
/-- A suffix following the last parameter of a canonical Item or Inner List. -/
def ParameterBoundary : List Char → Prop
  | [] => True
  | c :: _ => c = ' ' ∨ c = ')' ∨ c = ','

theorem parameter_boundary_is_bare_boundary {tail : List Char} (boundary : ParameterBoundary tail) :
    BareBoundary tail := by
  cases tail with
  | nil => trivial
  | cons _ _ => exact Or.inr boundary

private theorem parameter_stop (tail : List Char) (boundary : ParameterBoundary tail) :
    (tail.head?.map keyChar).getD false = false ∧
      (tail.head?.map (· == ';')).getD false = false ∧
      (tail.head?.map (· == '=')).getD false = false := by
  cases tail with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons c rest =>
    rcases boundary with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

theorem key_prefix_roundTrip (name wire tail : List Char)
    (encoded : serializeKey name = some wire) (stop : (tail.head?.map keyChar).getD false = false) :
    key (wire ++ tail) = some (name, tail) ∧ wire = name ∧ wire ≠ [] := by
  cases name with
  | nil => simp [serializeKey] at encoded
  | cons c rest =>
    simp only [serializeKey] at encoded
    split at encoded
    · rename_i valid
      simp only [Bool.and_eq_true] at valid
      obtain ⟨start, continued⟩ := valid
      simp only [Option.some.injEq] at encoded
      subst wire
      simp [key, word, start, takeWhile_append_stop keyChar rest tail continued stop]
    · contradiction

theorem put_append_of_fresh (name : Key) (value : α) (acc : OrderedMap α)
    (fresh : name ∉ acc.map Prod.fst) :
    put name value acc = acc ++ [(name, value)] := by
  induction acc with
  | nil => rfl
  | cons entry rest ih =>
    have distinct : entry.1 ≠ name := fun eq => fresh (by simp [eq])
    have later : name ∉ rest.map Prod.fst := fun occurs => fresh (by simp [occurs])
    simp [put, distinct, ih later]

private theorem parse_following_key (name nameWire tail : List Char)
    (encoded : serializeKey name = some nameWire)
    (stop : (tail.head?.map keyChar).getD false = false) :
    key ((nameWire ++ tail).dropWhile sp) = some (name, tail) := by
  obtain ⟨read, rfl, nonempty⟩ := key_prefix_roundTrip name nameWire tail encoded stop
  cases nameWire with
  | nil => contradiction
  | cons c rest =>
    have start : c ≠ ' ' := by
      intro equals
      subst c
      simp [serializeKey, keyStart, lower] at encoded
    simpa [List.dropWhile, sp, start] using read

private theorem parameter_omit_value (tail : List Char)
    (stop : (tail.head?.map (· == '=')).getD false = false) :
    parameterValue tail = some (.boolean true, tail) := by
  cases tail with
  | nil => rfl
  | cons c rest =>
    rw [parameterValue.eq_2]
    intro more eq
    simp_all

private theorem parameter_reads (name : Key) (value : Bare) (wire tail : List Char)
    (encoded : serializeParameter (name, value) = some wire)
    (keyStop : (tail.head?.map keyChar).getD false = false)
    (valueStop : (tail.head?.map (· == '=')).getD false = false)
    (boundary : BareBoundary tail) :
    ∃ body wireRest, wire = ';' :: body ∧ key ((body ++ tail).dropWhile sp) = some (name, wireRest) ∧
      parameterValue wireRest = some (value, tail) := by
  cases nameEncoded : serializeKey name with
  | none => simp [serializeParameter, nameEncoded] at encoded
  | some nameWire =>
    simp only [serializeParameter, nameEncoded, bind, Option.bind_some] at encoded
    split at encoded
    · injection encoded with eq
      exact ⟨nameWire, tail, eq.symm, parse_following_key name nameWire tail nameEncoded keyStop,
        parameter_omit_value tail valueStop⟩
    · simp only [Option.bind_eq_some_iff, Option.some.injEq] at encoded
      obtain ⟨valueWire, valueEncoded, rfl⟩ := encoded
      have valueRead := bare_prefix_roundTrip value valueWire tail valueEncoded boundary
      refine ⟨nameWire ++ '=' :: valueWire, '=' :: (valueWire ++ tail), rfl, ?_, valueRead⟩
      rw [List.append_assoc]
      exact parse_following_key name nameWire _ nameEncoded rfl

theorem parameter_wire_start (parameter : Key × Bare) (wire : List Char)
    (encoded : serializeParameter parameter = some wire) :
    ∃ body, wire = ';' :: body := by
  obtain ⟨body, _, begins, _, _⟩ :=
    parameter_reads parameter.1 parameter.2 wire [] encoded rfl rfl trivial
  exact ⟨body, begins⟩

private theorem parameters_parts (entries acc : Parameters) (parts : List (List Char))
    (encoded : entries.mapM serializeParameter = some parts) (tail : List Char)
    (boundary : ParameterBoundary tail) (unique : ((acc ++ entries).map Prod.fst).Nodup)
    (fuel : Nat) (fits : entries.length < fuel) :
    parameters fuel acc (parts.flatten ++ tail) = some (acc ++ entries, tail) := by
  induction entries generalizing acc parts fuel with
  | nil =>
    change some [] = some parts at encoded
    simp only [Option.some.injEq] at encoded
    subst parts
    cases fuel with
    | zero => simp at fits
    | succ fuel =>
      cases tail with
      | nil => simp [parameters]
      | cons c rest =>
        rcases boundary with rfl | rfl | rfl <;> simp [parameters]
  | cons parameter entries ih =>
    obtain ⟨name, value⟩ := parameter
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at encoded
    obtain ⟨first, firstEncoded, rest, restEncoded, rfl⟩ := encoded
    have later : (rest.flatten ++ tail).head? = some ';' ∨ rest = [] := by
      cases entries with
      | nil =>
        right
        exact (Option.some.inj restEncoded).symm
      | cons second more =>
        left
        simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure,
          Option.some.injEq] at restEncoded
        obtain ⟨secondWire, secondEncoded, _, _, rfl⟩ := restEncoded
        obtain ⟨_, begins⟩ := parameter_wire_start second secondWire secondEncoded
        simp [begins]
    have firstRead : ∃ body restValue, first = ';' :: body ∧
        key ((body ++ (rest.flatten ++ tail)).dropWhile sp) = some (name, restValue) ∧
        parameterValue restValue = some (value, rest.flatten ++ tail) := by
      rcases later with later | rfl
      · exact parameter_reads name value first _ firstEncoded (by rw [later]; rfl)
          (by rw [later]; rfl) (by
            generalize rest.flatten ++ tail = input at later ⊢
            cases input with
            | nil => trivial
            | cons c _ =>
              simp only [List.head?_cons, Option.some.injEq] at later
              exact .inl later)
      · exact parameter_reads name value first tail firstEncoded (parameter_stop tail boundary).1
          (parameter_stop tail boundary).2.2 (parameter_boundary_is_bare_boundary boundary)
    obtain ⟨body, restValue, rfl, keyRead, valueRead⟩ := firstRead
    have absent : name ∉ acc.map Prod.fst := by
      rw [List.map_append, List.map_cons] at unique
      exact fun member => (List.nodup_append.mp unique).2.2 name member name (by simp) rfl
    cases fuel with
    | zero => simp at fits
    | succ fuel =>
      simp only [List.flatten_cons, List.cons_append, List.append_assoc]
      simp only [parameters.eq_2, keyRead, valueRead, bind, Option.bind_some,
        put_append_of_fresh _ _ _ absent]
      simpa [List.append_assoc] using
        ih (acc ++ [(name, value)]) rest restEncoded
          (by simpa [List.append_assoc] using unique) fuel (by simpa using fits)

/-- Canonical serialization and parsing preserve the entire ordered parameter
    map and consume no octets belonging to the following grammatical element. -/
theorem parameters_prefix_roundTrip (entries : Parameters) (wire tail : List Char)
    (encoded : serializeParameters entries = some wire) (boundary : ParameterBoundary tail) :
    parameters ((wire ++ tail).length + 1) [] (wire ++ tail) = some (entries, tail) := by
  unfold serializeParameters at encoded
  split at encoded
  · rename_i keys
    obtain ⟨parts, partsEncoded, eq⟩ := Option.map_eq_some_iff.mp encoded
    subst wire
    have count : entries.length ≤ parts.flatten.length := by
      clear keys encoded
      induction entries generalizing parts with
      | nil => simp
      | cons parameter entries ih =>
        simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure,
          Option.some.injEq] at partsEncoded
        obtain ⟨first, firstEncoded, rest, restEncoded, rfl⟩ := partsEncoded
        obtain ⟨body, rfl⟩ := parameter_wire_start parameter first firstEncoded
        have shorter : entries.length ≤ rest.flatten.length := ih rest restEncoded
        simp only [List.length_cons, List.flatten_cons, List.length_append]
        omega
    exact parameters_parts entries [] parts partsEncoded tail boundary
      (by simpa [uniqueKeys] using keys) _ (by rw [List.length_append]; omega)
  · contradiction

end StructuredFields
