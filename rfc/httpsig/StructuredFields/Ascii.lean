module

public import StructuredFields.Bare

@[expose] public section

namespace StructuredFields

/- States no RFC rule: proof helper: every character is ASCII. -/
private def Ascii (wire : List Char) : Prop :=
  ∀ c ∈ wire, c.toNat < 128

/- States no RFC rule: proof helper: an ASCII prefix was consumed. -/
private def AsciiPrefix (input suffix : List Char) : Prop :=
  ∃ consumed, input = consumed ++ suffix ∧ Ascii consumed

private theorem ascii_append {left right : List Char} (first : Ascii left) (second : Ascii right) :
    Ascii (left ++ right) := by
  intro c present
  rcases List.mem_append.mp present with h | h
  · exact first c h
  · exact second c h

private theorem ascii_cons {c : Char} {rest : List Char} (first : c.toNat < 128)
    (other : Ascii rest) : Ascii (c :: rest) := by
  intro x present
  rcases List.mem_cons.mp present with rfl | h
  · exact first
  · exact other x h

private theorem ascii_prefix_refl (wire : List Char) : AsciiPrefix wire wire :=
  ⟨[], rfl, by simp [Ascii]⟩

private theorem ascii_prefix_trans {input middle suffix : List Char}
    (first : AsciiPrefix input middle) (second : AsciiPrefix middle suffix) :
    AsciiPrefix input suffix := by
  obtain ⟨head, hInput, headAscii⟩ := first
  obtain ⟨tail, hMiddle, tailAscii⟩ := second
  exact ⟨head ++ tail, by rw [hInput, hMiddle, List.append_assoc], ascii_append headAscii tailAscii⟩

private theorem ascii_prefix_cons {c : Char} {input suffix : List Char} (cAscii : c.toNat < 128)
    (rest : AsciiPrefix input suffix) : AsciiPrefix (c :: input) suffix := by
  obtain ⟨taken, rfl, valid⟩ := rest
  exact ⟨c :: taken, rfl, ascii_cons cAscii valid⟩

private theorem scan_ascii {test : Char → Bool} {input matched tail : List Char}
    (valid : ∀ c, test c = true → c.toNat < 128)
    (scan : Scan test input matched tail) : Ascii matched := by
  induction scan with
  | endOfInput => simp [Ascii]
  | stop => simp [Ascii]
  | next good _ ih => exact ascii_cons (valid _ good) ih

private theorem scan_ascii_prefix (test : Char → Bool) (input : List Char)
    (valid : ∀ c, test c = true → c.toNat < 128) :
    AsciiPrefix input (takeWhile test input).2 :=
  ⟨(takeWhile test input).1, scan_reconstruct (takeWhile_sound test input),
    scan_ascii valid (takeWhile_sound test input)⟩

private theorem digit_ascii (c : Char) (valid : digits c = true) : c.toNat < 128 := by
  simp only [digits, Bool.and_eq_true, decide_eq_true_eq, Char.le_def, UInt32.le_iff_toNat_le] at valid
  change 48 ≤ c.toNat ∧ c.toNat ≤ 57 at valid
  omega

private theorem lower_ascii (c : Char) (valid : lower c = true) : c.toNat < 128 := by
  simp only [lower, Bool.and_eq_true, decide_eq_true_eq, Char.le_def, UInt32.le_iff_toNat_le] at valid
  change 97 ≤ c.toNat ∧ c.toNat ≤ 122 at valid
  omega

private theorem upper_ascii (c : Char) (valid : 'A' ≤ c ∧ c ≤ 'Z') : c.toNat < 128 := by
  simp only [Char.le_def, UInt32.le_iff_toNat_le] at valid
  change 65 ≤ c.toNat ∧ c.toNat ≤ 90 at valid
  omega

private theorem visible_ascii (c : Char) (valid : visible c = true) : c.toNat < 128 := by
  simp only [visible, Bool.and_eq_true, decide_eq_true_eq] at valid
  omega

private theorem keyStart_ascii (c : Char) (valid : keyStart c = true) : c.toNat < 128 := by
  simp only [keyStart, Bool.or_eq_true, beq_iff_eq] at valid
  rcases valid with small | rfl
  · exact lower_ascii c small
  · decide

private theorem keyChar_ascii (c : Char) (valid : keyChar c = true) : c.toNat < 128 := by
  simp only [keyChar, Bool.or_eq_true] at valid
  rcases valid with (start | digit) | punctuation
  · exact keyStart_ascii c start
  · exact digit_ascii c digit
  · have member := List.contains_iff_mem.mp punctuation
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> decide

private theorem tokenStart_ascii (c : Char) (valid : tokenStart c = true) : c.toNat < 128 := by
  simp only [tokenStart, alpha, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at valid
  rcases valid with (lowercase | uppercase) | rfl
  · exact lower_ascii c lowercase
  · exact upper_ascii c uppercase
  · decide

private theorem word_ascii (start next : Char → Bool) (input wordValue suffix : List Char)
    (startAscii : ∀ c, start c = true → c.toNat < 128)
    (nextAscii : ∀ c, next c = true → c.toNat < 128)
    (parsed : word start next input = some (wordValue, suffix)) : AsciiPrefix input suffix := by
  cases input with
  | nil => simp [word] at parsed
  | cons c rest =>
    by_cases good : start c = true
    · simp only [word, good, ite_true, Option.some.injEq, Prod.mk.injEq] at parsed
      rw [← parsed.2]
      exact ascii_prefix_cons (startAscii c good) (scan_ascii_prefix next rest nextAscii)
    · simp [word, good] at parsed

private theorem digits_ascii (input : List Char) :
    AsciiPrefix input (takeWhile digits input).2 :=
  scan_ascii_prefix digits input digit_ascii

private theorem number_tail_ascii (negative : Bool) (whole wire tail : List Char) (value : Bare)
    (parsed : numberTail negative whole wire = some (value, tail)) : AsciiPrefix wire tail := by
  unfold numberTail at parsed
  split at parsed
  · rename_i rest
    cases read : takeWhile digits rest with
    | mk fraction suffix =>
      simp only [read] at parsed
      split at parsed
      · have same := (Prod.mk.inj (Option.some.inj parsed)).2
        have digitPrefix := digits_ascii rest
        rw [read] at digitPrefix
        exact ascii_prefix_cons (c := '.') (by decide) (same ▸ digitPrefix)
      · contradiction
  · dsimp at parsed
    split at parsed
    · have same := (Prod.mk.inj (Option.some.inj parsed)).2
      exact same ▸ ascii_prefix_refl _
    · contradiction

private theorem number_ascii (wire tail : List Char) (value : Bare)
    (parsed : number wire = some (value, tail)) : AsciiPrefix wire tail := by
  have sign : AsciiPrefix wire (numberSign wire).2 := by
    unfold numberSign
    split
    · exact ascii_prefix_cons (c := '-') (by decide) (ascii_prefix_refl _)
    · exact ascii_prefix_refl _
  cases signEq : numberSign wire with
  | mk negative core =>
    rw [signEq] at sign
    have integer := digits_ascii core
    cases read : takeWhile digits core with
    | mk whole suffix =>
      rw [read] at integer
      unfold number at parsed
      simp only [signEq, read] at parsed
      split at parsed
      · contradiction
      · exact ascii_prefix_trans sign (ascii_prefix_trans integer (number_tail_ascii _ _ _ _ _ parsed))

private theorem quoted_ascii (input body tail : List Char) (parsed : parseString input = some (body, tail)) :
    AsciiPrefix input tail := by
  fun_induction parseString input generalizing body tail <;> simp_all [Option.bind_eq_some_iff]
  case case1 =>
    exact ascii_prefix_cons (c := '"') (by decide) (ascii_prefix_refl _)
  case case3 c rest acceptable ih =>
    obtain ⟨inside, read, _, _⟩ := parsed
    have cAscii : c.toNat < 128 := by
      by_cases quote : c = '"'
      · rw [quote]; decide
      · rw [acceptable quote]; decide
    exact ascii_prefix_cons (c := '\\') (by decide) (ascii_prefix_cons cAscii (ih _ _ read))
  case case6 =>
    obtain ⟨inside, read, _, _⟩ := parsed
    exact ascii_prefix_cons (visible_ascii _ (by assumption)) (by solve_by_elim)

private theorem hex_ascii (c : Char) (n : Nat) (parsed : hex c = some n) : c.toNat < 128 := by
  unfold hex at parsed
  split at parsed
  · rename_i numeric
    exact digit_ascii c numeric
  · split at parsed
    · rename_i lowercaseHex
      simp only [Bool.and_eq_true, decide_eq_true_eq, Char.le_def, UInt32.le_iff_toNat_le] at lowercaseHex
      change 97 ≤ c.toNat ∧ c.toNat ≤ 102 at lowercaseHex
      omega
    · contradiction

private theorem display_ascii (input : List Char) (body : List UInt8) (tail : List Char)
    (parsed : parseDisplay input = some (body, tail)) : AsciiPrefix input tail := by
  fun_induction parseDisplay input generalizing body tail <;>
    simp_all [Option.bind_eq_some_iff, Prod.exists, bind]
  case case1 =>
    exact ascii_prefix_cons (c := '"') (by decide) (ascii_prefix_refl _)
  case case2 a b rest ih =>
    obtain ⟨x, readA, y, readB, inside, readRest, _⟩ := parsed
    exact ascii_prefix_cons (c := '%') (by decide)
      (ascii_prefix_cons (hex_ascii a x readA) (ascii_prefix_cons (hex_ascii b y readB) (ih _ _ readRest)))
  case case5 c rest _ _ valid ih =>
    obtain ⟨inside, read, _⟩ := parsed
    exact ascii_prefix_cons (visible_ascii c valid) (ih _ _ read)

private theorem sextet_ascii (c : Char) (n : Nat) (parsed : sextet c = some n) : c.toNat < 128 := by
  unfold sextet at parsed
  split at parsed
  · rename_i capital
    simp only [Bool.and_eq_true, decide_eq_true_eq] at capital
    exact upper_ascii c capital
  · split at parsed
    · rename_i small
      exact lower_ascii c small
    · split at parsed
      · rename_i numeric
        exact digit_ascii c numeric
      · split at parsed
        · rename_i plus
          have eq := beq_iff_eq.mp plus
          rw [eq]
          decide
        · split at parsed
          · rename_i slash
            have eq := beq_iff_eq.mp slash
            rw [eq]
            decide
          · contradiction

private theorem base64_ascii (input : List Char) (value : List UInt8)
    (parsed : decode64 input = some value) : Ascii input := by
  fun_induction decode64 input generalizing value <;>
    try simp_all only [bind, Option.bind_eq_some_iff, Option.some.injEq]
  all_goals
    first
    | exact (fun c present => (List.not_mem_nil present).elim)
    | contradiction
    | rcases parsed with ⟨a, ha, b, hb, rest⟩
      apply ascii_cons (sextet_ascii _ a ha)
      apply ascii_cons (sextet_ascii _ b hb)
      first
      | exact (fun c present => (List.not_mem_nil present).elim)
      | exact ascii_cons (c := '=') (by decide) (fun c present => (List.not_mem_nil present).elim)
      | exact ascii_cons (c := '=') (by decide)
          (ascii_cons (c := '=') (by decide) (fun c present => (List.not_mem_nil present).elim))
      | rcases rest with ⟨c, hc, rest⟩
        apply ascii_cons (sextet_ascii _ c hc)
        first
        | exact (fun c present => (List.not_mem_nil present).elim)
        | exact ascii_cons (c := '=') (by decide) (fun c present => (List.not_mem_nil present).elim)
        | rcases rest with ⟨d, hd, tail, read, _⟩
          apply ascii_cons (sextet_ascii _ d hd)
          first | assumption | solve_by_elim

private theorem bare_ascii (input : List Char) (value : Bare) (tail : List Char)
    (parsed : bare input = some (value, tail)) : AsciiPrefix input tail := by
  unfold bare at parsed
  split at parsed
  · simp only [bind, Option.bind_eq_some_iff, Prod.exists, Option.some.injEq, Prod.mk.injEq] at parsed
    obtain ⟨body, _, read, _, rfl⟩ := parsed
    exact ascii_prefix_cons (c := '"') (by decide) (quoted_ascii _ body _ read)
  · simp only [bind, Option.bind_eq_some_iff, Prod.exists, Option.some.injEq, Prod.mk.injEq] at parsed
    obtain ⟨body, _, read, name, valid, _, rfl⟩ := parsed
    exact ascii_prefix_cons (c := '%') (by decide)
      (ascii_prefix_cons (c := '"') (by decide) (display_ascii _ body _ read))
  · rename_i body
    split at parsed
    · rename_i encoded suffix scanned
      simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at parsed
      obtain ⟨payload, read, _, rfl⟩ := parsed
      have reconstructed := scan_reconstruct (takeWhile_sound (· != ':') body)
      rw [scanned] at reconstructed
      refine ⟨':' :: encoded ++ [':'], ?_, ascii_cons (by decide) ?_⟩
      · simp only [List.cons_append, List.append_assoc]
        exact congrArg (':' :: ·) reconstructed
      · exact ascii_append (base64_ascii _ payload read) (ascii_cons (by decide) (by simp [Ascii]))
    · contradiction
  · simp only [Option.some.injEq, Prod.mk.injEq] at parsed
    obtain ⟨_, rfl⟩ := parsed
    exact ascii_prefix_cons (c := '?') (by decide)
      (ascii_prefix_cons (c := '0') (by decide) (ascii_prefix_refl _))
  · simp only [Option.some.injEq, Prod.mk.injEq] at parsed
    obtain ⟨_, rfl⟩ := parsed
    exact ascii_prefix_cons (c := '?') (by decide)
      (ascii_prefix_cons (c := '1') (by decide) (ascii_prefix_refl _))
  · simp only [bind, Option.bind_eq_some_iff] at parsed
    obtain ⟨⟨numberValue, suffix⟩, read, result⟩ := parsed
    split at result
    · rename_i _ _ _ kind
      rw [kind] at read
      simp only [Option.some.injEq, Prod.mk.injEq] at result
      obtain ⟨_, rfl⟩ := result
      exact ascii_prefix_cons (c := '@') (by decide) (number_ascii _ _ _ read)
    · contradiction
  · split at parsed
    · exact number_ascii _ _ value parsed
    · simp only [bind, Option.bind_eq_some_iff, Prod.exists, Option.some.injEq, Prod.mk.injEq] at parsed
      obtain ⟨wordValue, _, read, _, rfl⟩ := parsed
      exact word_ascii tokenStart tokenChar _ wordValue _ tokenStart_ascii tokenChar_ascii read
  · contradiction

private theorem trim_ascii (test : Char → Bool) (input : List Char)
    (valid : ∀ c, test c = true → c.toNat < 128) : AsciiPrefix input (input.dropWhile test) := by
  induction input with
  | nil => exact ascii_prefix_refl _
  | cons c rest ih =>
    cases accepted : test c
    · simpa [List.dropWhile, accepted] using ascii_prefix_refl (c :: rest)
    · simpa [List.dropWhile, accepted] using ascii_prefix_cons (valid c accepted) ih

private theorem sp_ascii (c : Char) (valid : sp c = true) : c.toNat < 128 := by
  have eq : c = ' ' := by simpa [sp] using valid
  rw [eq]
  decide

private theorem ows_ascii (c : Char) (valid : ows c = true) : c.toNat < 128 := by
  simp only [ows, Bool.or_eq_true, beq_iff_eq] at valid
  rcases valid with space | rfl
  · exact sp_ascii c space
  · decide

private theorem parameter_value_ascii (input : List Char) (value : Bare) (tail : List Char)
    (parsed : parameterValue input = some (value, tail)) : AsciiPrefix input tail := by
  unfold parameterValue at parsed
  split at parsed
  · exact ascii_prefix_cons (c := '=') (by decide) (bare_ascii _ _ _ parsed)
  · exact (Prod.mk.inj (Option.some.inj parsed)).2 ▸ ascii_prefix_refl _

private theorem key_ascii (input : List Char) (value : Key) (tail : List Char)
    (parsed : key input = some (value, tail)) : AsciiPrefix input tail :=
  word_ascii keyStart keyChar input value tail keyStart_ascii keyChar_ascii parsed

private theorem parameters_ascii (fuel : Nat) (entries : Parameters) (input : List Char)
    (value : Parameters) (tail : List Char)
    (parsed : parameters fuel entries input = some (value, tail)) : AsciiPrefix input tail := by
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
      obtain ⟨name, suffix, readKey, param, remaining, readParam, readMore⟩ := parsed
      exact ascii_prefix_cons (c := ';') (by decide)
        (ascii_prefix_trans (trim_ascii sp _ sp_ascii)
          (ascii_prefix_trans (key_ascii _ _ _ readKey)
            (ascii_prefix_trans (parameter_value_ascii _ _ _ readParam) (ih _ _ readMore))))
    · exact (Prod.mk.inj (Option.some.inj parsed)).2 ▸ ascii_prefix_refl _

private theorem item_ascii (input : List Char) (value : Item) (tail : List Char)
    (parsed : item input = some (value, tail)) : AsciiPrefix input tail := by
  simp only [item, bind, Option.bind_eq_some_iff, Prod.exists, Option.some.injEq, Prod.mk.injEq] at parsed
  obtain ⟨bare, rest, bareParsed, ps, _, paramsParsed, _, rfl⟩ := parsed
  exact ascii_prefix_trans (bare_ascii _ _ _ bareParsed) (parameters_ascii _ _ _ _ _ paramsParsed)

private theorem inner_ascii (fuel : Nat) (acc : List Item) (input : List Char)
    (values : List Item) (params : Parameters) (tail : List Char)
    (parsed : inner fuel acc input = some ((values, params), tail)) : AsciiPrefix input tail := by
  induction fuel generalizing acc input with
  | zero => simp [inner] at parsed
  | succ fuel ih =>
    have trimmed := trim_ascii sp input sp_ascii
    simp only [inner] at parsed
    split at parsed
    · rename_i rest shape
      rw [shape] at trimmed
      simp only [bind, Option.bind_eq_some_iff, Prod.exists, Option.some.injEq, Prod.mk.injEq] at parsed
      obtain ⟨ps, _, read, _, rfl⟩ := parsed
      exact ascii_prefix_trans trimmed
        (ascii_prefix_cons (c := ')') (by decide) (parameters_ascii _ _ _ _ _ read))
    · simp only [bind, Option.bind_eq_some_iff, Prod.exists] at parsed
      obtain ⟨first, rest, read, remaining⟩ := parsed
      apply ascii_prefix_trans trimmed
      apply ascii_prefix_trans (item_ascii _ first rest read)
      split at remaining
      · exact ih _ _ remaining
      · exact ih _ _ remaining
      · contradiction

private theorem member_ascii (input : List Char) (value : Member) (tail : List Char)
    (parsed : member input = some (value, tail)) : AsciiPrefix input tail := by
  unfold member at parsed
  split at parsed
  · simp only [bind, Option.bind_eq_some_iff, Prod.exists, Option.some.injEq, Prod.mk.injEq] at parsed
    obtain ⟨values, params, _, read, _, rfl⟩ := parsed
    exact ascii_prefix_cons (c := '(') (by decide) (inner_ascii _ _ _ _ _ _ read)
  · simp only [bind, Option.bind_eq_some_iff, Prod.exists, Option.some.injEq, Prod.mk.injEq] at parsed
    obtain ⟨value, _, read, _, rfl⟩ := parsed
    exact item_ascii _ _ _ read

private theorem entry_ascii (input : List Char) (value : Key × Member) (tail : List Char)
    (parsed : entry input = some (value, tail)) : AsciiPrefix input tail := by
  simp only [entry, bind, Option.bind_eq_some_iff, Prod.exists] at parsed
  obtain ⟨name, rest, keyParsed, body⟩ := parsed
  have read := key_ascii input name rest keyParsed
  split at body
  · simp only [Option.bind_eq_some_iff, Prod.exists, Option.some.injEq, Prod.mk.injEq] at body
    obtain ⟨member, _, readMember, _, rfl⟩ := body
    exact ascii_prefix_trans read (ascii_prefix_cons (c := '=') (by decide) (member_ascii _ _ _ readMember))
  · simp only [Option.bind_eq_some_iff, Prod.exists, Option.some.injEq, Prod.mk.injEq] at body
    obtain ⟨params, _, readParams, _, rfl⟩ := body
    exact ascii_prefix_trans read (parameters_ascii _ _ _ _ _ readParams)

private theorem ascii_prefix_full {input : List Char} (parsed : AsciiPrefix input []) : Ascii input := by
  obtain ⟨consumed, eq, valid⟩ := parsed
  rw [List.append_nil] at eq
  exact eq.symm ▸ valid

private theorem comma_ascii {α σ : Type} (read : Parser α) (insert : σ → α → σ)
    (readAscii : ∀ input value suffix, read input = some (value, suffix) → AsciiPrefix input suffix)
    (fuel : Nat) (acc : σ) (input : List Char) (value : σ)
    (parsed : commaSeparated read insert fuel acc input = some value) : AsciiPrefix input [] := by
  induction fuel generalizing acc input with
  | zero => simp [commaSeparated] at parsed
  | succ fuel ih =>
    simp only [commaSeparated, bind, Option.bind_eq_some_iff, Prod.exists] at parsed
    obtain ⟨entry, rest, readEntry, body⟩ := parsed
    apply ascii_prefix_trans (readAscii _ _ _ readEntry)
    have trimmed := trim_ascii ows rest ows_ascii
    split at body
    · rename_i shape
      simpa only [shape] using trimmed
    · rename_i remaining shape
      rw [shape] at trimmed
      exact ascii_prefix_trans trimmed (ascii_prefix_cons (c := ',') (by decide)
        (ascii_prefix_trans (trim_ascii ows _ ows_ascii) (ih _ _ body)))
    · contradiction

private theorem ascii_guard (wire : List Char) (parsed : Option Field)
    (valid : ∀ value, parsed = some value → Ascii wire) :
    (if !(wire.all (fun c => c.toNat < 128)) then none else parsed) = parsed := by
  cases read : parsed with
  | none => simp
  | some value =>
    have ascii : (wire.all (fun c => c.toNat < 128)) = true := by
      simpa only [List.all_eq_true, decide_eq_true_eq, Ascii] using valid value read
    simp [ascii]

/-- The Item grammar and full SP framing imply ASCII for every successfully
    parsed field. The initial ASCII check leaves the result unchanged. -/
theorem parse_item_grammar (wire : List Char) :
    parse .item wire = (do
      let (value, suffix) ← item (wire.dropWhile sp)
      if (suffix.dropWhile sp).isEmpty then some (.item value) else none) := by
  unfold parse
  apply ascii_guard
  intro field read
  simp only [bind, Option.bind_eq_some_iff, Prod.exists] at read
  obtain ⟨value, suffix, parsed, frame⟩ := read
  split at frame
  · rename_i ended
    have whitespace := trim_ascii sp suffix sp_ascii
    rw [List.isEmpty_iff.mp ended] at whitespace
    exact ascii_prefix_full (ascii_prefix_trans (trim_ascii sp wire sp_ascii)
      (ascii_prefix_trans (item_ascii _ _ _ parsed) whitespace))
  · contradiction

/-- The List grammar, including empty fields and OWS around commas, only
    consumes ASCII octets. -/
theorem parse_list_grammar (wire : List Char) :
    parse .list wire =
      let chars := wire.dropWhile sp
      match chars with
      | [] => some (.list [])
      | _ => .list <$> (List.reverse <$> commaSeparated member (fun acc value => value :: acc)
          (chars.length + 1) [] chars) := by
  have trimming := trim_ascii sp wire sp_ascii
  unfold parse
  generalize wire.dropWhile sp = body at trimming ⊢
  cases body <;> apply ascii_guard <;> intro field read
  · exact ascii_prefix_full trimming
  · obtain ⟨members, reconstructed, _⟩ := Option.map_eq_some_iff.mp read
    obtain ⟨reversed, parsed, _⟩ := Option.map_eq_some_iff.mp reconstructed
    exact ascii_prefix_full (ascii_prefix_trans trimming
      (comma_ascii member (fun acc value => value :: acc) member_ascii _ [] _ reversed parsed))

/-- A successful Dictionary field parse also consumes only ASCII octets,
    including keys, optional member values, and their Parameters. -/
theorem parse_dictionary_grammar (wire : List Char) :
    parse .dictionary wire =
      let chars := wire.dropWhile sp
      match chars with
      | [] => some (.dictionary [])
      | _ => .dictionary <$> commaSeparated entry (fun acc value => put value.1 value.2 acc)
          (chars.length + 1) [] chars := by
  have trimming := trim_ascii sp wire sp_ascii
  unfold parse
  generalize wire.dropWhile sp = body at trimming ⊢
  cases body <;> apply ascii_guard <;> intro field read
  · exact ascii_prefix_full trimming
  · obtain ⟨entries, parsed, _⟩ := Option.map_eq_some_iff.mp read
    exact ascii_prefix_full (ascii_prefix_trans trimming
      (comma_ascii entry (fun acc value => put value.1 value.2 acc) entry_ascii _ [] _ entries parsed))

end StructuredFields
