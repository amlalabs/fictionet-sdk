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

/- RFC 9110 §5.1, verbatim:

   A field name labels the corresponding field value as having the
   semantics defined by that name.  For example, the Date header field
   is defined in Section 6.6.1 as containing the origination timestamp
   for the message in which it appears.

     field-name     = token

-/

/- RFC 9110 §5.6.2, verbatim:

   Tokens are short textual identifiers that do not include whitespace
   or delimiters.

     token          = 1*tchar

     tchar          = "!" / "#" / "$" / "%" / "&" / "'" / "*"
                    / "+" / "-" / "." / "^" / "_" / "`" / "|" / "~"
-/

def normalizeOne (field : Field) : Field :=
  { field with value := protocolBytes (HttpSemantics.evaluated (project field)) }

/- RFC 9110 §5.5, verbatim:

   A field value does not include leading or trailing whitespace.  When
   a specific version of HTTP allows such whitespace to appear in a
   message, a field parsing implementation MUST exclude such whitespace
   prior to evaluating the field value.
-/

/- RFC 9114 §10.3, verbatim:

   Similarly, HTTP/3 can transport field values that are not valid.
   While most values that can be encoded will not alter field parsing,
   carriage return (ASCII 0x0d), line feed (ASCII 0x0a), and the null
   character (ASCII 0x00) might be exploited by an attacker if they are
   translated verbatim.  Any request or response that contains a
   character not permitted in a field value MUST be treated as
   malformed.  Valid characters are defined by the "field-content" ABNF
   rule in Section 5.5 of [HTTP].
-/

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
keeps its position. Other names retain their original order and flags. -/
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

/- RFC 9110 §8.6, verbatim:

   A user agent SHOULD send Content-Length in a request when the method
   defines a meaning for enclosed content and it is not sending
   Transfer-Encoding.  For example, a user agent normally sends Content-
   Length in a POST request even when the value is 0 (indicating empty
   content).  A user agent SHOULD NOT send a Content-Length header field
   when the request message does not contain content and the method
   semantics do not anticipate such data.

   A server MAY send a Content-Length header field in a response to a
   HEAD request (Section 9.3.2); a server MUST NOT send Content-Length
   in such a response unless its field value equals the decimal number
   of octets that would have been sent in the content of a response if
   the same request had used the GET method.

   A server MAY send a Content-Length header field in a 304 (Not
   Modified) response to a conditional GET request (Section 15.4.5); a
   server MUST NOT send Content-Length in such a response unless its
   field value equals the decimal number of octets that would have been
   sent in the content of a 200 (OK) response to the same request.

   A server MUST NOT send a Content-Length header field in any response
   with a status code of 1xx (Informational) or 204 (No Content).  A
   server MUST NOT send a Content-Length header field in any 2xx
   (Successful) response to a CONNECT request (Section 9.3.6).

   Aside from the cases defined above, in the absence of Transfer-
   Encoding, an origin server SHOULD send a Content-Length header field
   when the content size is known prior to sending the complete header
   section.  This will allow downstream recipients to measure transfer
   progress, know when a received message is complete, and potentially
   reuse the connection for additional requests.

   Any Content-Length field value greater than or equal to zero is
   valid.  Since there is no predefined limit to the length of content,
   a recipient MUST anticipate potentially large decimal numerals and
   prevent parsing errors due to integer conversion overflows or
   precision loss due to integer conversion (Section 17.5).

   As a result, a sender MUST NOT forward a message with a Content-
   Length header field value that is known to be incorrect.

   Likewise, a sender MUST NOT forward a message with a Content-Length
   header field value that does not match the ABNF above, with one
   exception: a recipient of a Content-Length header field value
   consisting of the same decimal value repeated as a comma-separated
   list (e.g, "Content-Length: 42, 42") MAY either reject the message as
   invalid or replace that invalid field value with a single instance of
   the decimal value, since this likely indicates that a duplicate was
   generated or combined by an upstream message processor.
-/

/- RFC 9114 §4.1.2, verbatim:

   A malformed request or response is one that is an otherwise valid
   sequence of frames but is invalid due to:

   *  the presence of prohibited fields or pseudo-header fields,

   *  the absence of mandatory pseudo-header fields,

   *  invalid values for pseudo-header fields,

   *  pseudo-header fields after fields,

   *  an invalid sequence of HTTP messages,

   *  the inclusion of uppercase field names, or

   *  the inclusion of invalid characters in field names or values.

   A request or response that is defined as having content when it
   contains a Content-Length header field (Section 8.6 of [HTTP]) is
   malformed if the value of the Content-Length header field does not
   equal the sum of the DATA frame lengths received.  A response that is
   defined as never having content, even when a Content-Length is
   present, can have a non-zero Content-Length header field even though
   no content is included in DATA frames.

   Intermediaries that process HTTP requests or responses (i.e., any
   intermediary not acting as a tunnel) MUST NOT forward a malformed
   request or response.  Malformed requests or responses that are
   detected MUST be treated as a stream error of type H3_MESSAGE_ERROR.

   For malformed requests, a server MAY send an HTTP response indicating
   the error prior to closing or resetting the stream.  Clients MUST NOT
   accept a malformed response.  Note that these requirements are
   intended to protect against several types of common attacks against
   HTTP; they are deliberately strict because being permissive can
   expose implementations to these vulnerabilities.
-/

/- RFC 9114 §4.3, verbatim:

   Like HTTP/2, HTTP/3 employs a series of pseudo-header fields, where
   the field name begins with the : character (ASCII 0x3a).  These
   pseudo-header fields convey message control data; see Section 6.2 of
   [HTTP].

   Pseudo-header fields are not HTTP fields.  Endpoints MUST NOT
   generate pseudo-header fields other than those defined in this
   document.  However, an extension could negotiate a modification of
   this restriction; see Section 9.

   Pseudo-header fields are only valid in the context in which they are
   defined.  Pseudo-header fields defined for requests MUST NOT appear
   in responses; pseudo-header fields defined for responses MUST NOT
   appear in requests.  Pseudo-header fields MUST NOT appear in trailer
   sections.  Endpoints MUST treat a request or response that contains
   undefined or invalid pseudo-header fields as malformed.

   All pseudo-header fields MUST appear in the header section before
   regular header fields.  Any request or response that contains a
   pseudo-header field that appears in a header section after a regular
   header field MUST be treated as malformed.
-/

/-- RFC 9110 section 8.6: only the shared repeated-decimal case authorizes
replacement. In particular, the HTTP/1 empty-member recovery rule is not used.
The field and ordering guard prevents repair from erasing evidence of an
invalid name or pseudo-header placement (RFC 9114 sections 4.1.2 and 4.3). -/
def lengthParts (fields : List Field) : List Wire.Bytes :=
  (HttpSemantics.evaluatedValues (projectFields fields) (HttpSemantics.ascii "content-length")).flatMap
    (fun line => (line.splitOn (Wire.byte 44)).map HttpSemantics.trim)

/- RFC 9110 §7.6.1, verbatim:

   The "Connection" header field allows the sender to list desired
   control options for the current connection.
-/

/- RFC 9114 §4.1, verbatim:

   Transfer codings (see Section 7 of [HTTP/1.1]) are not defined for
   HTTP/3; the Transfer-Encoding header field MUST NOT be used.
-/

/- RFC 9114 §4.2, verbatim:

   HTTP/3 does not use the Connection header field to indicate
   connection-specific fields; in this protocol, connection-specific
   metadata is conveyed by other means.  An endpoint MUST NOT generate
   an HTTP/3 field section containing connection-specific fields; any
   message containing connection-specific fields MUST be treated as
   malformed.
-/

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


/-! ## RFC text of rules stated outside this package, or binding other parties

Each block below names the definitions that state it. HTTP field and
pseudo-header rules are stated by the shared HTTP semantics spec
(`specs/http-semantics`, namespace `HttpSemantics`), which this package
imports. -/

/- Binds intermediaries; this specification describes an endpoint, not an intermediary (scope note of `Http3ProtoSpec`). -/
/- RFC 9114 §4.1.2, verbatim:

   Intermediaries that process HTTP requests or responses (i.e., any
   intermediary not acting as a tunnel) MUST NOT forward a malformed
   request or response.  Malformed requests or responses that are
   detected MUST be treated as a stream error of type H3_MESSAGE_ERROR.
-/

/- Stated by: `HttpSemantics.receivedField`, `HttpSemantics.sentField`. -/
/- RFC 9114 §4.2, verbatim:

   Field names are strings containing a subset of ASCII characters.
   Properties of HTTP field names and values are discussed in more
   detail in Section 5.1 of [HTTP].  Characters in field names MUST be
   converted to lowercase prior to their encoding.  A request or
   response containing uppercase characters in field names MUST be
   treated as malformed.
-/

/- Binds intermediaries; this specification describes an endpoint, not an intermediary (scope note of `Http3ProtoSpec`). -/
/- RFC 9114 §4.2, verbatim:

   An intermediary transforming an HTTP/1.x message to HTTP/3 MUST
   remove connection-specific header fields as discussed in
   Section 7.6.1 of [HTTP], or their messages will be treated by other
   HTTP/3 endpoints as malformed.
-/

/- Stated by: `HttpSemantics.pseudoAllowed`. -/
/- RFC 9114 §4.3, verbatim:

   Pseudo-header fields are not HTTP fields.  Endpoints MUST NOT
   generate pseudo-header fields other than those defined in this
   document.  However, an extension could negotiate a modification of
   this restriction; see Section 9.
-/

/- Stated by: `HttpSemantics.sectionValid`. -/
/- RFC 9114 §4.3, verbatim:

   Pseudo-header fields are only valid in the context in which they are
   defined.  Pseudo-header fields defined for requests MUST NOT appear
   in responses; pseudo-header fields defined for responses MUST NOT
   appear in requests.  Pseudo-header fields MUST NOT appear in trailer
   sections.  Endpoints MUST treat a request or response that contains
   undefined or invalid pseudo-header fields as malformed.
-/

/- Stated by: `HttpSemantics.pseudoOrder`. -/
/- RFC 9114 §4.3, verbatim:

   All pseudo-header fields MUST appear in the header section before
   regular header fields.  Any request or response that contains a
   pseudo-header field that appears in a header section after a regular
   header field MUST be treated as malformed.
-/

/- Binds intermediaries; this specification describes an endpoint, not an intermediary (scope note of `Http3ProtoSpec`). -/
/- RFC 9114 §4.3.1, verbatim:

      To ensure that the HTTP/1.1 request line can be reproduced
      accurately, this pseudo-header field MUST be omitted when
      translating from an HTTP/1.1 request that has a request target in
      a method-specific form; see Section 7.1 of [HTTP].  Clients that
      generate HTTP/3 requests directly SHOULD use the :authority
      pseudo-header field instead of the Host header field.  An
      intermediary that converts an HTTP/3 request to HTTP/1.1 MUST
      create a Host field if one is not present in a request by copying
      the value of the :authority pseudo-header field.
-/

/- Stated by: `HttpSemantics.requestPseudo`. -/
/- RFC 9114 §4.3.1, verbatim:

   All HTTP/3 requests MUST include exactly one value for the :method,
   :scheme, and :path pseudo-header fields, unless the request is a
   CONNECT request; see Section 4.4.
-/

/- Stated by: `HttpSemantics.requestPseudo`. -/
/- RFC 9114 §4.3.1, verbatim:

   If the :scheme pseudo-header field identifies a scheme that has a
   mandatory authority component (including "http" and "https"), the
   request MUST contain either an :authority pseudo-header field or a
   Host header field.  If these fields are present, they MUST NOT be
   empty.  If both fields are present, they MUST contain the same value.
   If the scheme does not have a mandatory authority component and none
   is provided in the request target, the request MUST NOT contain the
   :authority pseudo-header or Host header fields.
-/

/- Stated by: `HttpSemantics.responsePseudo`. -/
/- RFC 9114 §4.3.2, verbatim:

   For responses, a single ":status" pseudo-header field is defined that
   carries the HTTP status code; see Section 15 of [HTTP].  This pseudo-
   header field MUST be included in all responses; otherwise, the
   response is malformed (see Section 4.1.2).
-/

/- Stated by: `HttpSemantics.connectAuthority`. -/
/- RFC 9114 §4.4, verbatim:

   A CONNECT request MUST be constructed as follows:

   *  The :method pseudo-header field is set to "CONNECT"

   *  The :scheme and :path pseudo-header fields are omitted

   *  The :authority pseudo-header field contains the host and port to
      connect to (equivalent to the authority-form of the request-target
      of CONNECT requests; see Section 7.1 of [HTTP]).
-/

/- Stated by: `Http3Spec.ConnectTargetRecommended`. -/
/- RFC 9114 §4.4, verbatim:

   Since CONNECT creates a tunnel to an arbitrary server, proxies that
   support CONNECT SHOULD restrict its use to a set of known ports or a
   list of safe request targets; see Section 9.3.6 of [HTTP] for more
   details.
-/

/- Binds the definition of an extension; this specification defines none. -/
/- RFC 9114 §9, verbatim:

   This document does not mandate a specific method for negotiating the
   use of an extension, but it notes that a setting (Section 7.2.4.1)
   could be used for that purpose.  If both peers set a value that
   indicates willingness to use the extension, then the extension can be
   used.  If a setting is used for extension negotiation, the default
   value MUST be defined in such a fashion that the extension is
   disabled if the setting is omitted.
-/

/- Stated by: `HttpSemantics.receivedField`. -/
/- RFC 9114 §10.3, verbatim:

   The HTTP/3 field encoding allows the expression of names that are not
   valid field names in the syntax used by HTTP (Section 5.1 of [HTTP]).
   Requests or responses containing invalid field names MUST be treated
   as malformed.  Therefore, an intermediary cannot translate an HTTP/3
   request or response containing an invalid field name into an HTTP/1.1
   message.
-/

/- QUIC's idle timeout, stated by the QUIC specification. -/
/- RFC 9114 §5.1, verbatim:

   Each QUIC endpoint declares an idle timeout during the handshake.  If
   the QUIC connection remains idle (no packets received) for longer
   than this duration, the peer will assume that the connection has been
   closed.  HTTP/3 implementations will need to open a new HTTP/3
   connection for new requests if the existing connection has been idle
   for longer than the idle timeout negotiated during the QUIC
   handshake, and they SHOULD do so if approaching the idle timeout; see
   Section 10.1 of [QUIC-TRANSPORT].
-/
