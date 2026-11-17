import Http3ProtoSpec

/-!
RFC 9114 sections 4.1.2 and 4.2; RFC 9204 section 7.1.3.

Shared HTTP semantics owns field grammar and repeated Content-Length recovery.
These adapters carry the actual QPACK field lines across that boundary. Their
never-index flags remain attached to the surviving occurrences. Normalization
does not lowercase names, trim pseudo-header values, or repair invalid octets.
The optional repeated-length repair is a receiver choice, not sender permission.
-/

namespace Http3Spec.Fields

abbrev Field := Qpack.FieldLine

def project (field : Field) : HttpSemantics.Field :=
  ⟨semanticsBytes field.name, semanticsBytes field.value⟩

def projectFields (fields : List Field) : List HttpSemantics.Field := fields.map project

def normalizeOne (field : Field) : Field :=
  { field with value := protocolBytes (HttpSemantics.evaluated (project field)) }

def normalize (fields : List Field) : List Field := fields.map normalizeOne

theorem normalize_name (field : Field) : (normalizeOne field).name = field.name := rfl
theorem normalize_never (field : Field) : (normalizeOne field).neverIndex = field.neverIndex := rfl

theorem normalize_value (field : Field) :
    semanticsBytes (normalizeOne field).value = HttpSemantics.evaluated (project field) :=
  semantics_protocol_bytes _

theorem normalize_metadata (fields : List Field) :
    (normalize fields).map (fun field => (field.name, field.neverIndex)) =
      fields.map (fun field => (field.name, field.neverIndex)) := by
  simp only [normalize, List.map_map, Function.comp_def, normalizeOne]

theorem trim_length (bytes : Wire.Bytes) : (HttpSemantics.trim bytes).length ≤ bytes.length := by
  unfold HttpSemantics.trim
  simp only [List.length_reverse]
  exact (List.dropWhile_sublist _).length_le.trans (by
    simpa only [List.length_reverse] using (List.dropWhile_sublist (l := bytes) HttpSemantics.wsp).length_le)

theorem normalize_value_length (field : Field) :
    (normalizeOne field).value.length ≤ field.value.length := by
  change (protocolBytes (HttpSemantics.evaluated (project field))).length ≤ field.value.length
  simp only [protocolBytes, List.length_map]
  unfold HttpSemantics.evaluated
  by_cases pseudo : HttpSemantics.pseudo (project field).name = true
  · rw [ite_eq_left pseudo]
    simp only [project, semanticsBytes, List.length_map, Nat.le_refl]
  · rw [ite_eq_right pseudo]
    simpa only [project, semanticsBytes, List.length_map] using trim_length (project field).value

def byteSize (fields : List Field) : Nat :=
  (fields.map (fun field => field.name.length + field.value.length)).sum

theorem normalize_size (fields : List Field) : byteSize (normalize fields) ≤ byteSize fields := by
  induction fields with
  | nil => exact Nat.le_refl _
  | cons field rest ih =>
    have bound := normalize_value_length field
    simp only [byteSize, normalize, List.map_cons, List.sum_cons, normalize_name] at *
    omega

theorem normalize_count (fields : List Field) : (normalize fields).length = fields.length :=
  List.length_map _

/-- One linear replacement pass follows one flag scan. The first occurrence
keeps its position. Other names retain their original order and flags. A Rust
implementation keeps field spans; this operation does not require copying
their byte strings. -/
def replaceFirst (target value : Bytes) (never : Bool) : List Field → List Field
  | [] => []
  | field :: rest =>
    if field.name = target then
      { field with value, neverIndex := never } :: rest.filter (fun later => later.name != target)
    else field :: replaceFirst target value never rest

def replaceRepeated (fields : List Field) (target value : Bytes) : List Field :=
  replaceFirst target value (fields.any (fun field => field.name == target && field.neverIndex)) fields

theorem replaceFirst_count (fields : List Field) (target value : Bytes) (never : Bool) :
    (replaceFirst target value never fields).length ≤ fields.length := by
  induction fields with
  | nil => exact Nat.le_refl _
  | cons field rest ih =>
    unfold replaceFirst
    split
    · simpa only [List.length_cons] using Nat.add_le_add_right (List.length_filter_le _ _) 1
    · simpa only [List.length_cons] using Nat.add_le_add_right ih 1

theorem replaceFirst_others (fields : List Field) (target value : Bytes) (never : Bool) :
    (replaceFirst target value never fields).filter (fun field => field.name != target) =
      fields.filter (fun field => field.name != target) := by
  induction fields with
  | nil => rfl
  | cons field rest ih =>
    unfold replaceFirst
    split
    · rename_i same
      simp [same, List.filter_filter]
    · rename_i different
      simp [different, ih]

theorem replaceFirst_protection (fields : List Field) (target value : Bytes) (never : Bool) :
    ∀ field ∈ replaceFirst target value never fields,
      field.name = target → field.neverIndex = never := by
  induction fields with
  | nil => simp [replaceFirst]
  | cons first rest ih =>
    unfold replaceFirst
    split
    · intro field member same
      rcases List.mem_cons.mp member with rfl | member
      · rfl
      · have different := (List.mem_filter.mp member).2
        simp [same] at different
    · rename_i different
      intro field member same
      rcases List.mem_cons.mp member with rfl | member
      · exact False.elim (different same)
      · exact ih field member same

theorem replaceRepeated_protection (fields : List Field) (target value : Bytes) :
    ∀ field ∈ replaceRepeated fields target value,
      field.name = target →
      field.neverIndex = fields.any (fun source => source.name == target && source.neverIndex) :=
  replaceFirst_protection _ _ _ _

/-- Replacement cannot silently remove the target field. If there was a
first occurrence, the first output occurrence has exactly the requested
value and combined protection flag. -/
theorem replaceFirst_target (fields : List Field) (target value : Bytes) (never : Bool) :
    (replaceFirst target value never fields).find? (fun field => field.name == target) =
      (fields.find? (fun field => field.name == target)).map
        (fun _ => (⟨target, value, never⟩ : Field)) := by
  induction fields with
  | nil => rfl
  | cons first rest ih =>
    by_cases same : first.name = target
    · simp [replaceFirst, same]
    · simp [replaceFirst, same, ih]

/-- RFC 9110 section 8.6: only the shared repeated-decimal case authorizes
replacement. In particular, the HTTP/1 empty-member recovery rule is not used.
The field and ordering guard prevents repair from erasing evidence of an
invalid name or pseudo-header placement (RFC 9114 sections 4.1.2 and 4.3). -/
def lengthParts (fields : List Field) : List Wire.Bytes :=
  (HttpSemantics.evaluatedValues (projectFields fields) (HttpSemantics.ascii "content-length")).flatMap
    (fun line => (line.splitOn (Wire.byte 44)).map HttpSemantics.trim)

/-- Reuse the first decimal member's exact spelling. Leading zeroes are
legal. No conversion through a bounded machine integer or an unbounded integer
serializer is needed. These parts are a mathematical source-span view. -/
def firstLengthValue (fields : List Field) : Bytes :=
  protocolBytes ((lengthParts fields).headD [])

theorem firstLengthValue_meaning (fields : List Field) (value : Nat)
    (repeated : HttpSemantics.contentLength .http3 (projectFields fields) = .repeated value) :
    HttpSemantics.decimal (semanticsBytes (firstLengthValue fields)) = some value := by
  unfold HttpSemantics.contentLength at repeated
  dsimp only at repeated
  simp only [show (HttpSemantics.Version.http3 == .http1) = false from rfl,
    Bool.false_eq_true, ite_false] at repeated
  cases lines : HttpSemantics.evaluatedValues (projectFields fields) (HttpSemantics.ascii "content-length") with
  | nil => simp only [lines] at repeated; cases repeated
  | cons line rest =>
    simp only [lines] at repeated
    have partsEq : lengthParts fields =
        (line :: rest).flatMap (fun entry => (entry.splitOn (Wire.byte 44)).map HttpSemantics.trim) := by
      simp only [lengthParts, lines]
    rw [← partsEq] at repeated
    cases parts : lengthParts fields with
    | nil => simp only [parts] at repeated; cases repeated
    | cons first tail =>
      simp only [parts] at repeated
      cases decimal : HttpSemantics.decimal first with
      | none => simp only [decimal] at repeated; cases repeated
      | some number =>
        simp only [decimal] at repeated
        split at repeated
        · split at repeated
          · cases repeated
          · cases repeated
            simpa only [firstLengthValue, parts, List.headD_cons, semantics_protocol_bytes] using decimal
        · cases repeated

theorem lower_without_upper (bytes : Wire.Bytes) (noUpper : bytes.any HttpSemantics.upper = false) :
    HttpSemantics.lower bytes = bytes := by
  induction bytes with
  | nil => rfl
  | cons byte rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at noUpper
    simp only [HttpSemantics.lower, List.map_cons, HttpSemantics.lowerByte,
      noUpper.1, Bool.false_eq_true, ite_false]
    exact congrArg (byte :: ·) (ih noUpper.2)

theorem received_name_canonical (field : Field)
    (valid : HttpSemantics.receivedField .http3 (project field) = true) :
    HttpSemantics.lower (semanticsBytes field.name) = semanticsBytes field.name := by
  have noUpper : (semanticsBytes field.name).any HttpSemantics.upper = false := by
    simp only [HttpSemantics.receivedField, HttpSemantics.multiplexName, project,
      Bool.and_eq_true] at valid
    have noUpper := valid.1.2
    simpa using noUpper
  exact lower_without_upper _ noUpper

theorem length_matches (field : Field)
    (canonical : HttpSemantics.lower (semanticsBytes field.name) = semanticsBytes field.name) :
    HttpSemantics.sameName (project field).name (HttpSemantics.ascii "content-length") =
      (field.name == Qpack.ascii "content-length") := by
  unfold HttpSemantics.sameName project
  rw [canonical, show HttpSemantics.lower (HttpSemantics.ascii "content-length") =
    HttpSemantics.ascii "content-length" by decide +kernel]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro equal
    have := congrArg protocolBytes equal
    simpa only [protocol_semantics_bytes,
      show protocolBytes (HttpSemantics.ascii "content-length") = Qpack.ascii "content-length" by decide +kernel] using this
  · intro equal
    rw [equal]
    decide +kernel

theorem length_lookup (fields : List Field)
    (canonical : ∀ field ∈ fields,
      HttpSemantics.lower (semanticsBytes field.name) = semanticsBytes field.name) :
    HttpSemantics.evaluatedValues (projectFields fields) (HttpSemantics.ascii "content-length") =
      (fields.filter (fun field => field.name == Qpack.ascii "content-length")).map
        (fun field => HttpSemantics.evaluated (project field)) := by
  simp only [HttpSemantics.evaluatedValues, projectFields, List.filter_map, List.map_map]
  congr 1
  apply List.filter_congr
  intro field member
  exact length_matches field (canonical field member)

theorem replaceFirst_matching (fields : List Field) (target value : Bytes) (never : Bool) :
    (replaceFirst target value never fields).filter (fun field => field.name == target) =
      if fields.any (fun field => field.name == target) then [⟨target, value, never⟩] else [] := by
  induction fields with
  | nil => rfl
  | cons first rest ih =>
    by_cases same : first.name = target
    · simp [replaceFirst, same, List.filter_filter]
    · simp [replaceFirst, same, ih]

theorem replaceFirst_name_source (fields : List Field) (target value : Bytes) (never : Bool) :
    ∀ field ∈ replaceFirst target value never fields,
      ∃ source ∈ fields, field.name = source.name := by
  induction fields with
  | nil => simp [replaceFirst]
  | cons first rest ih =>
    intro field member
    unfold replaceFirst at member
    split at member
    · rcases List.mem_cons.mp member with rfl | member
      · exact ⟨first, List.mem_cons_self, rfl⟩
      · exact ⟨field, List.mem_cons_of_mem _ (List.mem_filter.mp member).1, rfl⟩
    · rcases List.mem_cons.mp member with rfl | member
      · exact ⟨field, List.mem_cons_self, rfl⟩
      · obtain ⟨source, sourceMem, same⟩ := ih field member
        exact ⟨source, List.mem_cons_of_mem _ sourceMem, same⟩

theorem replaceFirst_other_values (fields : List Field) (target value : Bytes) (never : Bool)
    (fname : Wire.Bytes) (different : HttpSemantics.sameName (semanticsBytes target) fname = false) :
    HttpSemantics.values (projectFields (replaceFirst target value never fields)) fname =
      HttpSemantics.values (projectFields fields) fname := by
  induction fields with
  | nil => rfl
  | cons first rest ih =>
    by_cases same : first.name = target
    · simp only [replaceFirst, same, ite_true, projectFields, List.map_cons,
        HttpSemantics.values, List.filter_cons, project, different, Bool.false_eq_true, ite_false]
      simp only [List.filter_map, List.map_map, List.filter_filter]
      congr 1
      apply List.filter_congr
      intro field member
      by_cases targetName : field.name = target
      · simp [project, targetName, different]
      · simp [targetName]
    · simp only [replaceFirst, same, ite_false, projectFields, List.map_cons,
        HttpSemantics.values, List.filter_cons]
      split_ifs
      · simpa only [HttpSemantics.values, projectFields, List.map_cons] using congrArg ((project first).value :: ·) ih
      · exact ih

theorem decimal_trim (bytes : Wire.Bytes) (value : Nat)
    (parsed : HttpSemantics.decimal bytes = some value) : HttpSemantics.trim bytes = bytes := by
  have digits : bytes.all HttpSemantics.digit = true := by
    unfold HttpSemantics.decimal at parsed
    split at parsed
    · rename_i condition
      simp only [Bool.and_eq_true] at condition
      exact condition.2
    · cases parsed
  have drop (part : Wire.Bytes) (allDigits : part.all HttpSemantics.digit = true) :
      part.dropWhile HttpSemantics.wsp = part := by
    cases part with
    | nil => rfl
    | cons byte rest =>
      simp only [List.all_cons, Bool.and_eq_true] at allDigits
      have digit := allDigits.1
      have notSpace : HttpSemantics.wsp byte = false := by
        simp only [HttpSemantics.digit, Bool.and_eq_true, decide_eq_true_eq] at digit
        simp only [HttpSemantics.wsp, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        omega
      simp only [List.dropWhile_cons, notSpace, Bool.false_eq_true, ite_false]
  unfold HttpSemantics.trim
  rw [drop bytes digits, drop bytes.reverse (by simpa using digits), List.reverse_reverse]

/-- The concrete repeated-value replacement satisfies the shared forwarding
rule. Syntax validity and the repeated classification are facts checked on the
input. No property of the output is assumed. -/
theorem repeated_forward_length (fields : List Field) (value : Nat)
    (valid : (projectFields fields).all (HttpSemantics.receivedField .http3) = true)
    (repeated : HttpSemantics.contentLength .http3 (projectFields fields) = .repeated value) :
    HttpSemantics.ForwardLength .http3 (projectFields fields)
      (projectFields (replaceRepeated fields (Qpack.ascii "content-length") (firstLengthValue fields))) false := by
  have canonical : ∀ field ∈ fields,
      HttpSemantics.lower (semanticsBytes field.name) = semanticsBytes field.name := by
    intro field member
    exact received_name_canonical field (List.all_eq_true.mp valid _ (List.mem_map.mpr ⟨field, member, rfl⟩))
  have present : fields.any (fun field => field.name == Qpack.ascii "content-length") = true := by
    cases found : fields.any (fun field => field.name == Qpack.ascii "content-length") with
    | true => rfl
    | false =>
      have empty := length_lookup fields canonical
      have filtered : fields.filter (fun field => field.name == Qpack.ascii "content-length") = [] :=
        List.filter_eq_nil_iff.mpr (List.any_eq_false.mp found)
      rw [filtered, List.map_nil] at empty
      simp only [HttpSemantics.contentLength, empty] at repeated
      cases repeated
  have resultCanonical : ∀ field ∈ replaceRepeated fields (Qpack.ascii "content-length") (firstLengthValue fields),
      HttpSemantics.lower (semanticsBytes field.name) = semanticsBytes field.name := by
    intro field member
    obtain ⟨source, sourceMem, same⟩ := replaceFirst_name_source _ _ _ _ field member
    rw [same]
    exact canonical source sourceMem
  have decimal := firstLengthValue_meaning fields value repeated
  have lookup := length_lookup _ resultCanonical
  unfold replaceRepeated at lookup
  rw [replaceFirst_matching, present] at lookup
  simp only [ite_true, List.map_cons, List.map_nil] at lookup
  refine ⟨rfl, ?_, ?_⟩
  · rw [repeated]
    refine ⟨semanticsBytes (firstLengthValue fields), ?_, decimal⟩
    have evaluated : HttpSemantics.evaluated
        (project (⟨Qpack.ascii "content-length", firstLengthValue fields,
          fields.any (fun field => field.name == Qpack.ascii "content-length" && field.neverIndex)⟩ : Field)) =
        semanticsBytes (firstLengthValue fields) := by
      change (if HttpSemantics.pseudo (semanticsBytes (Qpack.ascii "content-length")) then
        semanticsBytes (firstLengthValue fields) else HttpSemantics.trim (semanticsBytes (firstLengthValue fields))) = _
      rw [show HttpSemantics.pseudo (semanticsBytes (Qpack.ascii "content-length")) = false by decide +kernel]
      exact decimal_trim _ _ decimal
    simpa only [replaceRepeated, evaluated] using lookup
  · intro fname different
    apply replaceFirst_other_values
    have symmetric : HttpSemantics.sameName (semanticsBytes (Qpack.ascii "content-length")) fname =
        HttpSemantics.sameName fname (HttpSemantics.ascii "content-length") := by
      rw [show semanticsBytes (Qpack.ascii "content-length") = HttpSemantics.ascii "content-length" by decide +kernel]
      unfold HttpSemantics.sameName
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro equal
        exact beq_iff_eq.mpr (beq_iff_eq.mp equal).symm
      · intro equal
        exact beq_iff_eq.mpr (beq_iff_eq.mp equal).symm
    rw [symmetric, different]

def repairContentLength (fields : List Field) : List Field :=
  let normalized := normalize fields
  let shared := projectFields normalized
  if shared.all (HttpSemantics.receivedField .http3) && HttpSemantics.pseudoOrder false shared then
    match HttpSemantics.contentLength .http3 shared with
    | .repeated _ => replaceRepeated normalized (Qpack.ascii "content-length") (firstLengthValue normalized)
    | _ => normalized
  else normalized

theorem invalid_length_not_repaired (fields : List Field)
    (invalid : HttpSemantics.contentLength .http3 (projectFields (normalize fields)) = .invalid) :
    repairContentLength fields = normalize fields := by
  simp [repairContentLength, invalid]

theorem repair_count (fields : List Field) :
    (repairContentLength fields).length ≤ fields.length := by
  unfold repairContentLength
  dsimp only
  split_ifs
  · split
    · exact (replaceFirst_count _ _ _ _).trans (Nat.le_of_eq (normalize_count fields))
    · exact Nat.le_of_eq (normalize_count fields)
  · exact Nat.le_of_eq (normalize_count fields)

private def lengthLine (value : String) (never : Bool) : Field :=
  ⟨Qpack.ascii "content-length", Qpack.ascii value, never⟩

example : repairContentLength [lengthLine " 05, 5 " false, lengthLine "5" true] =
    [lengthLine "05" true] := by decide +kernel

example : repairContentLength [lengthLine "5, 05" false, lengthLine "5" true] =
    [lengthLine "5" true] := by decide +kernel

example : repairContentLength [lengthLine "5,,5" true] = [lengthLine "5,,5" true] ∧
    repairContentLength [lengthLine "5,6" false] = [lengthLine "5,6" false] ∧
    repairContentLength [lengthLine "5," true] = [lengthLine "5," true] := by decide +kernel

/-- Invalid uppercase names and a late pseudo-header survive unchanged, so
later mandatory message validation cannot be bypassed by requesting repair. -/
example :
    repairContentLength [lengthLine "5" false, ⟨Qpack.ascii "Content-Length", Qpack.ascii "5", true⟩] =
      [lengthLine "5" false, ⟨Qpack.ascii "Content-Length", Qpack.ascii "5", true⟩] ∧
    repairContentLength [lengthLine "5, 5" false, ⟨Qpack.ascii ":method", Qpack.ascii "GET", false⟩] =
      [lengthLine "5, 5" false, ⟨Qpack.ascii ":method", Qpack.ascii "GET", false⟩] := by decide +kernel

example : normalize [⟨Qpack.ascii ":path", Qpack.ascii " / ", true⟩,
    ⟨Qpack.ascii "x-value", Qpack.ascii " a ", true⟩] =
    [⟨Qpack.ascii ":path", Qpack.ascii " / ", true⟩,
      ⟨Qpack.ascii "x-value", Qpack.ascii "a", true⟩] := by decide +kernel

#print axioms normalize_metadata
#print axioms normalize_size
#print axioms repair_count
#print axioms replaceFirst_others
#print axioms replaceRepeated_protection
#print axioms replaceFirst_target
#print axioms firstLengthValue_meaning
#print axioms repeated_forward_length
#print axioms invalid_length_not_repaired

end Http3Spec.Fields
