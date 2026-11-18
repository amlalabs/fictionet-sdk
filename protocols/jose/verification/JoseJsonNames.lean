module

public import JoseIndexedAgreement
public import JsonProtoSpec.ScannedNames

@[expose] public section

open Aeneas Aeneas.Std Result Wire fictionet_proto_json
open JoseAsciiAgreement

namespace JoseJsonNames

/-- UTF-8 of decoded JSON characters, in the JOSE byte representation. -/
def nameBytes (chars : List Char) : Bytes := JoseProtoSpec.utf8 (String.ofList chars)

theorem nameBytes_injective : Function.Injective nameBytes := by
  have octets : ∀ (a b : UInt8), byte a.toNat = byte b.toNat → a = b := by
    intro a b same
    apply UInt8.toNat_inj.mp
    have values := congrArg UScalar.val same
    have aFits : a.toNat < 256 := a.toNat_lt
    have bFits : b.toNat < 256 := b.toNat_lt
    simpa [byte, UScalar.val, Nat.mod_eq_of_lt aFits, Nat.mod_eq_of_lt bFits] using values
  intro left right same
  have encoded := (List.map_inj_right octets).mp
    (show (String.ofList left).toUTF8.data.toList.map (fun b => byte b.toNat) =
      (String.ofList right).toUTF8.data.toList.map (fun b => byte b.toNat) from same)
  apply String.ofList_injective
  apply String.toByteArray_inj.mp
  rw [String.toUTF8_eq_toByteArray, String.toUTF8_eq_toByteArray] at encoded
  exact ByteArray.ext (Array.toList_inj.mp encoded)

private def scalarBytes (c : Char) : Bytes :=
  (String.utf8EncodeChar c).map (fun b => byte b.toNat)

private theorem nameBytes_cons (c : Char) (tail : List Char) :
    nameBytes (c :: tail) = scalarBytes c ++ nameBytes tail := by
  simp only [nameBytes, JoseProtoSpec.utf8, String.toUTF8_eq_toByteArray, String.toByteArray_ofList]
  rw [List.utf8Encode_cons, List.utf8Encode_singleton, ByteArray.toList_data_append,
    List.toList_data_toByteArray, List.map_append]
  rfl

private theorem scalarBytes_ascii {c : Char} (fits : c.toNat ≤ 127) :
    scalarBytes c = [byte c.toNat] := by
  change c.val.toNat ≤ 127 at fits
  change (String.utf8EncodeChar c).map (fun b => byte b.toNat) = [byte c.val.toNat]
  rw [String.utf8EncodeChar, ite_eq_left fits]
  simp only [List.map_cons, List.map_nil, UInt8.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega : c.val.toNat < 256)]

private theorem scalarBytes_non_ascii {c : Char} (high : 127 < c.toNat) :
    ¬ IsAscii (scalarBytes c) := by
  change 127 < c.val.toNat at high
  have low : ¬ c.val.toNat ≤ 127 := by omega
  intro ascii
  have continuation : 127 < (byte (c.val.toNat % 64 + 128)).val := by
    rw [byte_val, Nat.mod_eq_of_lt (by omega : c.val.toNat % 64 + 128 < 256)]
    omega
  have byteMember : byte (c.val.toNat % 64 + 128) ∈ scalarBytes c := by
    have shift : (UInt8.ofNat (c.val.toNat % 64 + 128)).toNat =
        c.val.toNat % 64 + 128 := by
      rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    simp only [scalarBytes, String.utf8EncodeChar, low, ↓reduceIte]
    split
    · simp only [List.map_cons, List.map_nil, List.mem_cons, shift, true_or, or_true]
    · split <;> simp only [List.map_cons, List.map_nil, List.mem_cons, shift, true_or, or_true]
  have accepted := ascii _ byteMember
  scalar_tac

private theorem notAscii_append_left {left right : Bytes} (high : ¬ IsAscii left) :
    ¬ IsAscii (left ++ right) :=
  fun accepted => high (fun octet present => accepted octet (List.mem_append_left _ present))

private theorem notAscii_append_right {left right : Bytes} (high : ¬ IsAscii right) :
    ¬ IsAscii (left ++ right) :=
  fun accepted => high (fun octet present => accepted octet (List.mem_append_right _ present))

/-- The concrete scanner's per-scalar obligation at the JOSE interface.
An ASCII scalar supplies its exact source spelling. A non-ASCII scalar
supplies the source prefix where the JOSE comparator stops. -/
def ScalarSpellingAt (source : Slice U8) (first closing : Nat) : Prop :=
  ∀ (position next : Usize) (code : U32) (spelling : Spelling),
    first ≤ position.val → next.val ≤ closing →
    lex.scalar_at source position = ok (.Ok (next, code, spelling)) →
    (code.val ≤ 127 ∧
      AsciiScalar (source.val.slice first closing) (position.val - first) (next.val - first)
        (byte code.val)) ∨
    (127 < code.val ∧ NonAsciiHead (source.val.slice first closing) (position.val - first))

private theorem add_one_value {position next : Usize} (advances : position + 1#usize = ok next) :
    next.val = position.val + 1 := by
  have addition := UScalar.add_equiv position 1#usize
  rw [advances] at addition
  exact addition.2.1

private theorem body_spelling {source : Slice U8} {first : Nat} {position ending : Usize}
    {codes : List U32} {size : Nat} {spelling : Spelling}
    (body : JsonProtoSpec.StringBody source position ending codes size spelling)
    (within : ending.val ≤ source.val.length)
    (classifies : ScalarSpellingAt source first (ending.val - 1))
    (atOrAfter : first ≤ position.val) (chars : List Char)
    (agreement : chars.map Char.toNat = codes.map (·.val)) :
    AsciiSpelling (source.val.slice first (ending.val - 1)) (position.val - first) (nameBytes chars) ∨
      (∃ checks, NonAsciiSpelling (source.val.slice first (ending.val - 1))
        (position.val - first) checks) ∧
        ¬ IsAscii (nameBytes chars) := by
  induction body generalizing chars with
  | @close position ending _ advance =>
    have endValue := add_one_value advance
    have closes : ending.val - 1 = position.val := by omega
    have length : (source.val.slice first (ending.val - 1)).length = position.val - first := by
      rw [closes, List.slice_length, Nat.min_eq_right (by omega)]
    have empty : chars = [] := by simpa using agreement
    subst chars
    rw [← length]
    exact Or.inl .endOfInput
  | @scalar position _ next code spelling _ ending codes _ _ _ _ read _ tail ih =>
    have progress := JsonProtoSpec.scalar_at_progress source position
    rw [read, WP.spec_ok] at progress
    have advances : position.val < next.val := by
      obtain ⟨_, _, width, _, positive, consumed⟩ := progress
      omega
    have nextLe : next.val ≤ ending.val - 1 := by have work := tail.work.1; omega
    cases chars with
    | nil => simp at agreement
    | cons c chars =>
      obtain ⟨codeVal, agrees⟩ := List.cons.inj (by simpa only [List.map_cons] using agreement)
      rw [nameBytes_cons]
      rcases classifies position next code spelling atOrAfter nextLe read with
        ⟨ascii, written⟩ | ⟨high, written⟩
      · rw [scalarBytes_ascii (by omega : c.toNat ≤ 127), codeVal]
        rcases ih within classifies (by omega) chars agrees with rest | ⟨⟨checks, rest⟩, nonAscii⟩
        · exact Or.inl (.scalar written rest)
        · exact Or.inr ⟨⟨checks + 1, .scalar written rest⟩, notAscii_append_right nonAscii⟩
      · exact Or.inr ⟨⟨1, .nonAscii written⟩,
          notAscii_append_left (scalarBytes_non_ascii (by omega : 127 < c.toNat))⟩

/-- A successful shared scanner run supplies the exact name and quoted span.
With scalar spelling agreement, this name also characterizes the concrete
JOSE ASCII comparator. -/
theorem decoded_name_spelling {source : Slice U8} {start ending limit : Usize} {spelling : Spelling}
    (scanned : lex.scan_string source start limit = ok (.Ok (ending, spelling)))
    (classifies : ScalarSpellingAt source (start.val + 1) (ending.val - 1)) :
    ∃ first chars, start + 1#usize = ok first ∧ JsonProtoSpec.NameScalars source first chars ∧
      DecodedSpelling (source.val.slice (start.val + 1) (ending.val - 1)) (nameBytes chars) := by
  have bounds := JsonProtoSpec.scan_string_spec source start limit
  rw [scanned, WP.spec_ok] at bounds
  obtain ⟨first, _, _, _, advances, body, _⟩ := bounds.2.2
  have starts := add_one_value advances
  rw [← starts] at classifies ⊢
  obtain ⟨chars, reading, meanings, _⟩ := body.name_scalars
  refine ⟨first, chars, advances, reading, ?_⟩
  have spelled := body_spelling body bounds.2.1 classifies (Nat.le_refl _) chars meanings
  simp only [Nat.sub_self] at spelled
  rcases spelled with ascii | ⟨⟨_, spelling⟩, nonAscii⟩
  · exact .ascii ascii
  · exact .nonAscii spelling nonAscii

/-- The concrete JOSE comparator and shared JSON name interpretation agree
on every ASCII query when the scalar derivation covers the source span. -/
theorem translated_name_comparison {source input query : Slice U8}
    {start ending limit : Usize} {spelling : Spelling}
    (scanned : lex.scan_string source start limit = ok (.Ok (ending, spelling)))
    (classifies : ScalarSpellingAt source (start.val + 1) (ending.val - 1))
    (sameBytes : input.val = source.val.slice (start.val + 1) (ending.val - 1))
    (ascii : IsAscii query.val) :
    ∃ first chars, start + 1#usize = ok first ∧ JsonProtoSpec.NameScalars source first chars ∧
      fictionet_proto_jose.indexed.ascii_eq input query = ok (decide (nameBytes chars = query.val)) := by
  obtain ⟨first, chars, advance, names, spelled⟩ := decoded_name_spelling scanned classifies
  rw [← sameBytes] at spelled
  exact ⟨first, chars, advance, names, spelled.compares ascii⟩

private theorem source_byte {source : Slice U8} {position : Usize} {octet : U8}
    (read : source.val[position.val]? = some octet) :
    lex.byte source position = ok (.Ok octet) := by
  have bound := (List.getElem?_eq_some_iff.mp read).1
  have inside : ¬ position ≥ Slice.len source := by scalar_tac
  simp [lex.byte, inside, Slice.index_usize, read]

private theorem source_literal {source : Slice U8} {position : Usize} {octet : U8}
    (read : source.val[position.val]? = some octet) (lo : 32#u8 ≤ octet) (hi : octet ≤ 127#u8)
    (notQuote : octet ≠ 34#u8) (notSlash : octet ≠ 92#u8) :
    ∃ next : Usize, next.val = position.val + 1 ∧
      lex.scalar_at source position =
        ok (.Ok (next, core.convert.num.FromU32U8.from octet, .Canonical)) := by
  have fits := (List.getElem?_eq_some_iff.mp read).1
  obtain ⟨next, advances, nextVal⟩ := JoseCodec.ok_of_spec
    (Usize.add_spec (x := position) (y := 1#usize) (by have := Slice.length_ineq source; scalar_tac))
  have notControl : ¬ octet.val ≤ 31 := by scalar_tac
  have loNat : 32 ≤ octet.val := by scalar_tac
  have hiNat : octet.val ≤ 127 := by scalar_tac
  refine ⟨next, nextVal, ?_⟩
  simp only [lex.scalar_at, source_byte read, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  split
  · exact (notSlash rfl).elim
  · exact (notQuote rfl).elim
  · simp [notControl, loNat, hiNat, advances, lift]

private theorem literal_scalar_spelling {source : Slice U8} {first closing : Nat}
    {position next : Usize} {code : U32} {spelling : Spelling} {octet : U8}
    (atOrAfter : first ≤ position.val) (nextLe : next.val ≤ closing)
    (closingInSource : closing ≤ source.val.length)
    (decoded : lex.scalar_at source position = ok (.Ok (next, code, spelling)))
    (read : source.val[position.val]? = some octet) (lo : 32#u8 ≤ octet) (hi : octet ≤ 127#u8)
    (notQuote : octet ≠ 34#u8) (notSlash : octet ≠ 92#u8) :
    code.val ≤ 127 ∧ AsciiScalar (source.val.slice first closing) (position.val - first)
      (next.val - first) (byte code.val) := by
  obtain ⟨actual, actualVal, shared⟩ := source_literal read lo hi notQuote notSlash
  rw [shared] at decoded
  have returned := core.result.Result.Ok.inj (Result.ok_injective decoded)
  have actualNext : actual = next := congrArg Prod.fst returned
  have actualCode : core.convert.num.FromU32U8.from octet = code :=
    congrArg (fun pair => pair.2.1) returned
  have sameNext : next.val = position.val + 1 := by
    rw [← actualNext, actualVal]
  have sameCode : code.val = octet.val := by
    rw [← actualCode, core.convert.num.FromU32U8.from_val_eq]
  have nextOffset : next.val - first = (position.val - first) + 1 := by omega
  have sameOffset : first + (position.val - first) = position.val := by omega
  have viewed : (source.val.slice first closing)[position.val - first]? = some octet := by
    rw [List.getElem?_slice _ _ _ _ (by omega), sameOffset, read]
  have sameOctet : byte code.val = octet := by rw [sameCode, byte_val_self]
  refine ⟨by scalar_tac, ?_⟩
  rw [nextOffset, sameOctet]
  exact .literal viewed lo hi notQuote notSlash

/-- The scalar spelling obligation follows directly from the translated
lexer for a span of literal ASCII between the quotes. -/
theorem ScalarSpellingAt.of_literal_ascii {source : Slice U8} {first closing : Nat}
    (closingInSource : closing ≤ source.val.length)
    (literals : ∀ i, first ≤ i → i < closing →
      ∃ octet : U8, source.val[i]? = some octet ∧ 32#u8 ≤ octet ∧ octet ≤ 127#u8 ∧
        octet ≠ 34#u8 ∧ octet ≠ 92#u8) : ScalarSpellingAt source first closing := by
  intro position next code spelling atOrAfter nextLe decoded
  have beforeClosing : position.val < closing := by
    have progress := JsonProtoSpec.scalar_at_progress source position
    rw [decoded, WP.spec_ok] at progress
    obtain ⟨_, _, width, _, positive, consumed⟩ := progress
    omega
  obtain ⟨octet, read, lo, hi, notQuote, notSlash⟩ := literals _ atOrAfter beforeClosing
  exact .inl (literal_scalar_spelling atOrAfter nextLe closingInSource decoded read lo hi notQuote notSlash)

/-- Each of JSON's short escapes gives the same ASCII byte in the shared
scalar reader and the JOSE comparator, including an escaped quote or slash. -/
theorem short_escape_spelling {source : Slice U8} {first closing : Nat}
    {position next : Usize} {code : U32} {spelling : Spelling} {letter octet : U8}
    (firstLe : first ≤ position.val) (nextLe : next.val ≤ closing)
    (closingInSource : closing ≤ source.val.length)
    (decoded : lex.scalar_at source position = ok (.Ok (next, code, spelling)))
    (slash : source.val[position.val]? = some 92#u8)
    (second : source.val[position.val + 1]? = some letter)
    (escape : ShortEscape letter octet) : code.val ≤ 127 ∧
      AsciiScalar (source.val.slice first closing) (position.val - first) (next.val - first)
        (byte code.val) := by
  have secondInSource := (List.getElem?_eq_some_iff.mp second).1
  have sourceFits := source.length_ineq
  obtain ⟨atSecond, advance, atSecondVal⟩ := JoseCodec.ok_of_spec
    (Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
  change atSecond.val = position.val + 1 at atSecondVal
  obtain ⟨actual, finish, actualVal⟩ := JoseCodec.ok_of_spec
    (Usize.add_spec (x := atSecond) (y := 1#usize) (by scalar_tac))
  have readSecond : source.val[atSecond.val]? = some letter := by rw [atSecondVal, second]
  have shared : lex.scalar_at source position =
      ok (.Ok (actual, core.convert.num.FromU32U8.from octet,
        if letter = 47#u8 then .Alternate else .Canonical)) := by
    have readSlash := source_byte (position := position) slash
    have readLetter := source_byte (position := atSecond) readSecond
    cases escape <;>
      simp [lex.scalar_at, lex.escape_at, readSlash, readLetter, advance, finish,
        core.result.Result.Insts.CoreOpsTry.branch] <;> rfl
  rw [shared] at decoded
  have returned := core.result.Result.Ok.inj (Result.ok_injective decoded)
  have actualNext : actual = next := congrArg Prod.fst returned
  have actualCode : core.convert.num.FromU32U8.from octet = code :=
    congrArg (fun pair => pair.2.1) returned
  have sameNext : next.val = position.val + 2 := by scalar_tac
  have sameCode : code.val = octet.val := by
    rw [← actualCode, core.convert.num.FromU32U8.from_val_eq]
  have nextOffset : next.val - first = (position.val - first) + 2 := by omega
  have startOffset : first + (position.val - first) = position.val := by omega
  have letterOffset : first + (position.val - first + 1) = position.val + 1 := by omega
  have firstByte : (source.val.slice first closing)[position.val - first]? = some 92#u8 := by
    rw [List.getElem?_slice _ _ _ _ (by omega), startOffset, slash]
  have secondByte : (source.val.slice first closing)[position.val - first + 1]? = some letter := by
    rw [List.getElem?_slice _ _ _ _ (by omega), letterOffset, second]
  have sameOctet : byte code.val = octet := by rw [sameCode, byte_val_self]
  refine ⟨?_, ?_⟩
  · rw [sameCode]
    cases escape <;> decide
  · rw [nextOffset, sameOctet]
    exact .short escape firstByte secondByte

private def HighCode
    (result : core.result.Result (Usize × U32 × Spelling) fictionet_proto_json.Error) : Prop :=
  match result with
  | .Err _ => True
  | .Ok (_, code, _) => 127 < code.val

private theorem finish_utf8_high (position width : Usize) (code : U32) (wide : 2 ≤ width.val) :
    WP.spec (lex.finish_utf8 position code width) HighCode := by
  by_cases high : 127 < code.val
  · unfold lex.finish_utf8
    apply WP.spec_bind (JsonProtoSpec.lexer_width_positive code)
    intro measured _
    split
    · simp [HighCode]
    · apply WP.spec_bind (JsonProtoSpec.lexer_validate_scalar_spec code)
      intro result _
      cases result <;> simp [HighCode, high, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · have ascii : code.val ≤ 127 := by omega
    have one : lex.utf8_width code = ok 1#usize := by
      simp [lex.utf8_width, UScalar.le_equiv, ascii]
    have different : width.val ≠ 1 := by omega
    simp [lex.finish_utf8, one, different, HighCode]

private theorem utf8_loop_high (source : Slice U8) (cursor ending width : Usize) (code : U32)
    (inBounds : ending.val ≤ source.val.length) (ordered : cursor.val ≤ ending.val)
    (wide : 2 ≤ width.val) :
    WP.spec (lex.utf8_continuations_loop source cursor ending code width) HighCode := by
  induction rank : ending.val - cursor.val using Nat.strong_induction_on generalizing cursor code with
  | h remaining ih =>
    rw [lex.utf8_continuations_loop]
    split
    · rename_i equal
      rw [equal]
      exact finish_utf8_high ending width code wide
    · rename_i unequal
      have different : cursor.val ≠ ending.val := fun h => unequal (UScalar.eq_of_val_eq h)
      have cursorInside : cursor.val < source.val.length := by omega
      have bound := source.length_ineq
      apply WP.spec_bind (Slice.index_usize_spec source cursor cursorInside)
      intro next _
      simp only [lift, bind_ok]
      split
      · simp [HighCode]
      · apply WP.spec_bind (U32.ShiftLeft_IScalar_spec code 6#i32 (by decide) (by decide))
        intro shifted _
        apply WP.spec_bind (Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac))
        intro advanced hAdvanced
        have advancedVal : advanced.val = cursor.val + 1 := hAdvanced
        exact ih _ (by omega) advanced _ (by omega) rfl

private theorem utf8_width_high (source : Slice U8) (start width : Usize) (head : U8)
    (room : start.val + width.val ≤ source.val.length) (wide : 2 ≤ width.val)
    (small : width.val ≤ 4) :
    WP.spec (do
      let mask ← 127#u8 >>> width
      let cursor ← start + 1#usize
      let ending ← start + width
      lex.utf8_continuations source cursor ending (core.convert.num.FromU32U8.from (head &&& mask)) width)
      HighCode := by
  apply WP.spec_bind (U8.ShiftRight_spec 127#u8 width (by scalar_tac))
  intro mask _
  have bound := source.length_ineq
  apply WP.spec_bind (Usize.add_spec (x := start) (y := 1#usize) (by scalar_tac))
  intro cursor cursorVal
  apply WP.spec_bind (Usize.add_spec (x := start) (y := width) (by omega))
  intro ending endingVal
  have cursorIndex : cursor.val = start.val + 1 := cursorVal
  exact utf8_loop_high source cursor ending width _ (by omega) (by omega) wide

private theorem utf8_at_high (source : Slice U8) (start : Usize) (head : U8)
    (inBounds : start.val ≤ source.val.length) : WP.spec (lex.utf8_at source start head) HighCode := by
  unfold lex.utf8_at
  repeat' split
  all_goals try solve | exact (WP.spec_ok _).mpr True.intro
  all_goals
    apply WP.spec_bind (Usize.sub_spec (x := Slice.len source) (y := start) (by scalar_tac))
    intro available sub
    have availableVal : available.val = source.val.length - start.val := sub.1
    split
    · simp [HighCode]
    · simp only [lift, bind_ok]
      exact utf8_width_high source start _ head (by scalar_tac) (by decide) (by decide)

/-- A high UTF-8 leading byte accepted by the shared lexer denotes a
non-ASCII scalar. The JOSE comparator stops at that same source byte. -/
theorem utf8_scalar_spelling {source : Slice U8} {first closing : Nat}
    {position next : Usize} {code : U32} {spelling : Spelling} {head : U8}
    (firstLe : first ≤ position.val) (nextLe : next.val ≤ closing)
    (closingInSource : closing ≤ source.val.length)
    (decoded : lex.scalar_at source position = ok (.Ok (next, code, spelling)))
    (read : source.val[position.val]? = some head) (high : 127#u8 < head) :
    127 < code.val ∧ NonAsciiHead (source.val.slice first closing) (position.val - first) := by
  have advance := JsonProtoSpec.scalar_at_progress source position
  rw [decoded, WP.spec_ok] at advance
  obtain ⟨_, _, width, _, positive, consumed⟩ := advance
  have bound := (List.getElem?_eq_some_iff.mp read).1
  have ge32 : 32 ≤ head.val := by scalar_tac
  have notAscii : ¬ head.val ≤ 127 := by scalar_tac
  have notControl : ¬ head.val ≤ 31 := by omega
  have utf8Read : lex.utf8_at source position head = ok (.Ok (next, code, spelling)) := by
    simp only [lex.scalar_at, source_byte read, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
      at decoded
    split at decoded
    · change 127 < 92 at high
      omega
    · change 127 < 34 at high
      omega
    · simpa [ge32, notAscii, notControl] using decoded
  have decodedHigh := utf8_at_high source position head (by omega)
  rw [utf8Read, WP.spec_ok] at decodedHigh
  refine ⟨decodedHigh, .literal ?_ high⟩
  rw [List.getElem?_slice _ _ _ _ (by omega), show first + (position.val - first) = position.val by omega,
    read]

private theorem wire_byte_eq {n : Nat} {octet : U8} (value : octet.val = n) : byte n = octet := by
  rw [← value, byte_val_self]

private theorem decimal_hex {raw digit : U8} (low : 48 ≤ raw.val) (high : raw.val ≤ 57)
    (value : digit.val = raw.val - 48) : HexDigit raw digit := by
  let index : Fin 10 := ⟨raw.val - 48, by omega⟩
  have rawEq : byte (48 + index.val) = raw := wire_byte_eq (by dsimp [index]; omega)
  have digitEq : byte index.val = digit := wire_byte_eq value
  rw [← rawEq, ← digitEq]
  exact .decimal index

private theorem capital_hex {raw digit : U8} (low : 65 ≤ raw.val) (high : raw.val ≤ 70)
    (value : digit.val = raw.val - 65 + 10) : HexDigit raw digit := by
  let index : Fin 6 := ⟨raw.val - 65, by omega⟩
  have rawEq : byte (65 + index.val) = raw := wire_byte_eq (by dsimp [index]; omega)
  have digitEq : byte (10 + index.val) = digit := wire_byte_eq (by dsimp [index]; omega)
  rw [← rawEq, ← digitEq]
  exact .capital index

private theorem lowercase_hex {raw digit : U8} (low : 97 ≤ raw.val) (high : raw.val ≤ 102)
    (value : digit.val = raw.val - 97 + 10) : HexDigit raw digit := by
  let index : Fin 6 := ⟨raw.val - 97, by omega⟩
  have rawEq : byte (97 + index.val) = raw := wire_byte_eq (by dsimp [index]; omega)
  have digitEq : byte (10 + index.val) = digit := wire_byte_eq (by dsimp [index]; omega)
  rw [← rawEq, ← digitEq]
  exact .lowercase index

private theorem hex_digit_bound {raw digit : U8} (hex : HexDigit raw digit) : digit.val < 16 := by
  cases hex with
  | decimal n => fin_cases n <;> decide +kernel
  | capital n => fin_cases n <;> decide +kernel
  | lowercase n => fin_cases n <;> decide +kernel

private theorem hex_digit_zero {raw digit : U8} (hex : HexDigit raw digit) :
    digit.val = 0 ↔ raw = 48#u8 := by
  cases hex with
  | decimal n => fin_cases n <;> decide +kernel
  | capital n => fin_cases n <;> decide +kernel
  | lowercase n => fin_cases n <;> decide +kernel

/-- The hexadecimal loop consumes consecutive bytes and accumulates the
value in base 16, preserving the original byte spelling of each digit. -/
private inductive HexSequence (source : List U8) : Nat → Nat → Nat → Nat → Prop where
  | done : HexSequence source position 0 acc acc
  | digit (read : source[position]? = some raw) (interpreted : HexDigit raw nibble)
      (rest : HexSequence source (position + 1) count (acc * 16 + nibble.val) decoded) :
      HexSequence source position (count + 1) acc decoded

private def HexValue (source : List U8) (position count acc : Nat)
    (result : core.result.Result U32 fictionet_proto_json.Error) : Prop :=
  match result with
  | .Err _ => True
  | .Ok decoded => HexSequence source position count acc decoded.val

private theorem hex_loop_value (source : Slice U8) (start cursor : Usize) (acc : U32)
    (room : start.val + 4 ≤ source.val.length) (afterStart : start.val ≤ cursor.val)
    (beforeEnd : cursor.val ≤ start.val + 4) (accumulated : acc.val < 16 ^ (cursor.val - start.val)) :
    WP.spec (lex.hex_quad_loop source start acc cursor)
      (HexValue source.val cursor.val (start.val + 4 - cursor.val) acc.val) := by
  induction rank : start.val + 4 - cursor.val using Nat.strong_induction_on generalizing cursor acc with
  | h remaining ih =>
    rw [lex.hex_quad_loop]
    have bound := source.length_ineq
    apply WP.spec_bind (Usize.add_spec (x := start) (y := 4#usize) (by scalar_tac))
    intro ending endingSpec
    have endingVal : ending.val = start.val + 4 := endingSpec
    split
    · rename_i same
      have empty : start.val + 4 - cursor.val = 0 := by rw [same]; omega
      rw [WP.spec_ok]
      rw [HexValue, ← rank, empty]
      exact .done
    · rename_i different
      have valDifferent : cursor.val ≠ ending.val := fun same => different (UScalar.eq_of_val_eq same)
      have inside : cursor.val < source.val.length := by omega
      have digits : cursor.val - start.val ≤ 3 := by omega
      have powerBound : 16 ^ (cursor.val - start.val) ≤ 4096 :=
        Nat.pow_le_pow_right (by decide) digits
      apply WP.spec_bind (Slice.index_usize_spec source cursor inside)
      intro raw rawSpec
      have rawByte : source.val[cursor.val]? = some raw := by
        rw [List.getElem?_eq_getElem inside, rawSpec]
      have accumulate (digit : U8) (hex : HexDigit raw digit) :
          WP.spec (do
            let shifted ← acc * 16#u32
            let updated ← shifted + core.convert.num.FromU32U8.from digit
            let next ← cursor + 1#usize
            lex.hex_quad_loop source start updated next)
            (HexValue source.val cursor.val remaining acc.val) := by
        have digitBound := hex_digit_bound hex
        have u32Room : 65535 ≤ U32.max := by rw [U32.max_eq]; decide
        apply WP.spec_bind (U32.mul_spec (x := acc) (y := 16#u32) (by
          change acc.val * 16 ≤ U32.max
          omega))
        intro shifted shiftedSpec
        have converted := core.convert.num.FromU32U8.from_val_eq digit
        have shiftedVal : shifted.val = acc.val * 16 := shiftedSpec
        apply WP.spec_bind (U32.add_spec (x := shifted) (y := core.convert.num.FromU32U8.from digit)
          (by rw [converted]; omega))
        intro updated updatedSpec
        apply WP.spec_bind (Usize.add_spec (x := cursor) (y := 1#usize) (by
          change cursor.val + 1 ≤ Usize.max
          omega))
        intro next nextSpec
        have nextVal : next.val = cursor.val + 1 := nextSpec
        have nextDigits : next.val - start.val = cursor.val - start.val + 1 := by omega
        have updatedVal : updated.val = acc.val * 16 + digit.val := by
          rw [updatedSpec, shiftedVal, converted]
        have updatedFits : updated.val < 16 ^ (next.val - start.val) := by
          rw [nextDigits, Nat.pow_succ]
          omega
        have count : remaining = (start.val + 4 - next.val) + 1 := by omega
        apply WP.spec_mono (ih _ (by omega) next updated (by omega) (by omega) updatedFits rfl)
        intro result exactValue
        cases result with
        | Err _ => trivial
        | Ok decoded =>
          change HexSequence source.val next.val (start.val + 4 - next.val) updated.val decoded.val
            at exactValue
          change HexSequence source.val cursor.val remaining acc.val decoded.val
          rw [count]
          exact .digit rawByte hex (by simpa only [← nextVal, ← updatedVal] using exactValue)
      simp only [UScalar.le_equiv, show (48#u8 : U8).val = 48 from rfl,
        show (57#u8 : U8).val = 57 from rfl, show (65#u8 : U8).val = 65 from rfl,
        show (70#u8 : U8).val = 70 from rfl, show (97#u8 : U8).val = 97 from rfl,
        show (102#u8 : U8).val = 102 from rfl]
      repeat' split
      all_goals try solve | exact (WP.spec_ok _).mpr True.intro
      all_goals
        first
        | apply WP.spec_bind (U8.sub_spec (x := raw) (y := 48#u8) (by change 48 ≤ raw.val; omega))
          intro digit digitSpec
          simp only [lift, bind_ok]
          exact accumulate digit (decimal_hex (by omega) (by omega) digitSpec.1)
        | apply WP.spec_bind (U8.sub_spec (x := raw) (y := 65#u8) (by change 65 ≤ raw.val; omega))
          intro letter letterSpec
          have letterVal : letter.val = raw.val - 65 := letterSpec.1
          apply WP.spec_bind (U8.add_spec (x := letter) (y := 10#u8) (by
            change letter.val + 10 ≤ U8.max
            rw [U8.max_eq]
            omega))
          intro digit digitSpec
          have digitVal : digit.val = letter.val + 10 := digitSpec
          simp only [lift, bind_ok]
          exact accumulate digit (capital_hex (by omega) (by omega) (by omega))
        | apply WP.spec_bind (U8.sub_spec (x := raw) (y := 97#u8) (by change 97 ≤ raw.val; omega))
          intro letter letterSpec
          have letterVal : letter.val = raw.val - 97 := letterSpec.1
          apply WP.spec_bind (U8.add_spec (x := letter) (y := 10#u8) (by
            change letter.val + 10 ≤ U8.max
            rw [U8.max_eq]
            omega))
          intro digit digitSpec
          have digitVal : digit.val = letter.val + 10 := digitSpec
          simp only [lift, bind_ok]
          exact accumulate digit (lowercase_hex (by omega) (by omega) (by omega))

private theorem hex_quad_value (source : Slice U8) (start : Usize) :
    WP.spec (lex.hex_quad source start) (fun result =>
      match result with
      | .Ok code => start.val + 4 ≤ source.val.length ∧ HexSequence source.val start.val 4 0 code.val
      | .Err _ => True) := by
  unfold lex.hex_quad
  dsimp only
  split
  · simp
  · apply WP.spec_bind (Usize.sub_spec (x := Slice.len source) (y := start) (by scalar_tac))
    intro available sub
    have availableVal : available.val = source.val.length - start.val := sub.1
    split
    · simp
    · have room : start.val + 4 ≤ source.val.length := by scalar_tac
      have count : start.val + 4 - start.val = 4 := by omega
      apply WP.spec_mono (hex_loop_value source start start 0#u32 room (Nat.le_refl _) (by omega)
        (by simp))
      intro result computed
      cases result with
      | Err _ => trivial
      | Ok code => exact ⟨room, by rw [HexValue, count] at computed; exact computed⟩

private def SurrogateValue (start : Usize)
    (result : core.result.Result (Usize × U32 × Spelling) fictionet_proto_json.Error) : Prop :=
  match result with
  | .Ok (ending, code, _) => start.val ≤ ending.val ∧ 127 < code.val
  | .Err _ => True

private theorem surrogate_value (source : Slice U8) (start : Usize) (high : U32)
    (highLower : 55296 ≤ high.val) :
    WP.spec (lex.surrogate_pair source start high) (SurrogateValue start) := by
  unfold lex.surrogate_pair
  split
  · simp [SurrogateValue]
  · rename_i highUpper
    dsimp only
    split
    · simp [SurrogateValue]
    · rename_i inBounds
      have inside : start.val < source.val.length := by scalar_tac
      have bound := source.length_ineq
      apply WP.spec_bind (Slice.index_usize_spec source start inside)
      intro first _
      split
      · simp [SurrogateValue]
      · apply WP.spec_bind (Usize.add_spec (x := start) (y := 1#usize) (by scalar_tac))
        intro second secondSpec
        have secondVal : second.val = start.val + 1 := secondSpec
        by_cases secondInside : second.val < source.val.length
        · rw [JsonProtoSpec.lexerByteInBounds source second secondInside]
          simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
          split
          · simp [SurrogateValue]
          · apply WP.spec_bind (Usize.add_spec (x := start) (y := 2#usize) (by scalar_tac))
            intro quad quadSpec
            have quadVal : quad.val = start.val + 2 := quadSpec
            apply WP.spec_bind (hex_quad_value source quad)
            intro lowResult checked
            cases lowResult with
            | Err _ => simp [SurrogateValue,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
            | Ok low =>
              have room : quad.val + 4 ≤ source.val.length := checked.1
              simp only [bind_ok, Bool.or_eq_true, decide_eq_true_eq, UScalar.lt_equiv]
              split
              · simp [SurrogateValue]
              · rename_i lowRange
                apply WP.spec_bind (U32.sub_spec (x := high) (y := 55296#u32) (by scalar_tac))
                intro highOffset highSpec
                apply WP.spec_bind (U32.mul_spec (x := highOffset) (y := 1024#u32) (by scalar_tac))
                intro shifted shiftedSpec
                apply WP.spec_bind (U32.add_spec (x := 65536#u32) (y := shifted) (by scalar_tac))
                intro plane planeSpec
                apply WP.spec_bind (U32.sub_spec (x := low) (y := 56320#u32) (by scalar_tac))
                intro lowOffset lowSpec
                apply WP.spec_bind (U32.add_spec (x := plane) (y := lowOffset) (by scalar_tac))
                intro scalar scalarSpec
                apply WP.spec_bind (JsonProtoSpec.lexer_validate_scalar_spec scalar)
                intro valid _
                cases valid with
                | Err _ => simp [SurrogateValue,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
                | Ok _ =>
                  simp only [bind_ok]
                  apply WP.spec_bind (Usize.add_spec (x := start) (y := 6#usize) (by scalar_tac))
                  intro ending endingSpec
                  rw [WP.spec_ok]
                  exact ⟨by scalar_tac, by scalar_tac⟩
        · rw [JsonProtoSpec.lexerByteOutOfBounds source second (Nat.le_of_not_gt secondInside)]
          simp [SurrogateValue, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

private def UnicodeValue (source : Slice U8) (start : Usize)
    (result : core.result.Result (Usize × U32 × Spelling) fictionet_proto_json.Error) : Prop :=
  match result with
  | .Ok (ending, code, _) => ∃ unit : U32,
    HexSequence source.val start.val 4 0 unit.val ∧ start.val + 4 ≤ ending.val ∧
      ((code = unit ∧ ending.val = start.val + 4) ∨ (55296 ≤ unit.val ∧ 127 < code.val))
  | .Err _ => True

private theorem unicode_value (source : Slice U8) (start : Usize) :
    WP.spec (lex.unicode_escape source start) (UnicodeValue source start) := by
  unfold lex.unicode_escape
  apply WP.spec_bind (hex_quad_value source start)
  intro result checked
  cases result with
  | Err _ => simp [UnicodeValue, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok unit =>
    have room : start.val + 4 ≤ source.val.length := checked.1
    have bound := source.length_ineq
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    apply WP.spec_bind (Usize.add_spec (x := start) (y := 4#usize) (by scalar_tac))
    intro ending endingSpec
    have endVal : ending.val = start.val + 4 := endingSpec
    simp only [lex.is_surrogate, bind_ok, Bool.and_eq_true, decide_eq_true_eq, UScalar.le_equiv]
    split
    · rename_i surrogate
      have lower : 55296 ≤ unit.val := surrogate.1
      apply WP.spec_mono (surrogate_value source ending unit lower)
      intro outcome following
      cases outcome with
      | Err _ => trivial
      | Ok result =>
        obtain ⟨final, code, spelling⟩ := result
        have advances : ending.val ≤ final.val := following.1
        exact ⟨unit, checked.2, by omega, .inr ⟨lower, following.2⟩⟩
    · apply WP.spec_bind (JsonProtoSpec.lexer_validate_scalar_spec unit)
      intro valid _
      cases valid with
      | Err _ => simp [UnicodeValue,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      | Ok _ =>
        simp only [bind_ok]
        apply WP.spec_bind (Usize.sub_spec (x := ending) (y := 1#usize) (by scalar_tac))
        intro last lastSpec
        have lastVal : last.val = ending.val - 1 := lastSpec.1
        apply WP.spec_bind (Slice.index_usize_spec source last (by scalar_tac))
        intro lastByte _
        have reports : WP.spec (lex.unicode_escape_spelling unit lastByte) (fun _ => True) := by
          unfold lex.unicode_escape_spelling
          repeat' split
          all_goals simp
        apply WP.spec_bind reports
        intro spelling _
        rw [WP.spec_ok]
        exact ⟨unit, checked.2, by omega, .inl ⟨rfl, endVal⟩⟩

private theorem HexSequence.quad {source : List U8} {position value : Nat}
    (spelling : HexSequence source position 4 0 value) :
    ∃ r0 r1 r2 r3 n0 n1 n2 n3 : U8,
      source[position]? = some r0 ∧ source[position + 1]? = some r1 ∧
      source[position + 2]? = some r2 ∧ source[position + 3]? = some r3 ∧
      HexDigit r0 n0 ∧ HexDigit r1 n1 ∧ HexDigit r2 n2 ∧ HexDigit r3 n3 ∧
      value = n0.val * 4096 + n1.val * 256 + n2.val * 16 + n3.val := by
  cases spelling with
  | @digit _ r0 n0 _ _ _ read0 digit0 after0 =>
    cases after0 with
    | @digit _ r1 n1 _ _ _ read1 digit1 after1 =>
      cases after1 with
      | @digit _ r2 n2 _ _ _ read2 digit2 after2 =>
        cases after2 with
        | @digit _ r3 n3 _ _ _ read3 digit3 after3 =>
          cases after3
          exact ⟨r0, r1, r2, r3, n0, n1, n2, n3, read0, read1, read2, read3,
            digit0, digit1, digit2, digit3, by omega⟩

private theorem quoted_byte {source : Slice U8} {first closing position : Nat} {octet : U8}
    (start : first ≤ position) (beforeEnd : position < closing)
    (closingInSource : closing ≤ source.val.length)
    (read : source.val[position]? = some octet) :
    (source.val.slice first closing)[position - first]? = some octet := by
  rw [List.getElem?_slice _ _ _ _ (by omega), show first + (position - first) = position by omega,
    read]

/-- The translated Unicode escape branch agrees with JOSE on its ASCII
values. A non-ASCII scalar, including a surrogate pair, stops comparison
within the first escape. -/
theorem unicode_escape_spelling {source : Slice U8} {first closing : Nat}
    {position next : Usize} {code : U32} {spelling : Spelling}
    (firstLe : first ≤ position.val) (nextLe : next.val ≤ closing)
    (closingInSource : closing ≤ source.val.length)
    (decoded : lex.scalar_at source position = ok (.Ok (next, code, spelling)))
    (slash : source.val[position.val]? = some 92#u8)
    (letter : source.val[position.val + 1]? = some 117#u8) :
    (code.val ≤ 127 ∧ AsciiScalar (source.val.slice first closing) (position.val - first)
      (next.val - first) (byte code.val)) ∨
    (127 < code.val ∧ NonAsciiHead (source.val.slice first closing) (position.val - first)) := by
  have letterInSource := (List.getElem?_eq_some_iff.mp letter).1
  have sourceFits := source.length_ineq
  obtain ⟨atLetter, advance, atLetterVal⟩ := JoseCodec.ok_of_spec
    (Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
  obtain ⟨quad, more, quadVal⟩ := JoseCodec.ok_of_spec
    (Usize.add_spec (x := atLetter) (y := 1#usize) (by scalar_tac))
  have readLetter : source.val[atLetter.val]? = some 117#u8 := by
    simpa only [show atLetter.val = position.val + 1 from atLetterVal] using letter
  have exactQuad : quad.val = position.val + 2 := by scalar_tac
  have parses : lex.unicode_escape source quad = ok (.Ok (next, code, spelling)) := by
    simp only [lex.scalar_at, lex.escape_at, source_byte slash, source_byte readLetter, advance, more,
      bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at decoded
    exact decoded
  have computed := unicode_value source quad
  rw [parses, WP.spec_ok] at computed
  obtain ⟨unit, digits, firstEscapeFits, decodes⟩ := computed
  obtain ⟨r0, r1, r2, r3, n0, n1, n2, n3, read0, read1, read2, read3, digit0, digit1, digit2, digit3,
    unitVal⟩ := digits.quad
  have fits : position.val + 6 ≤ next.val := by omega
  have spanByte (offset : Nat) {octet : U8} (inEscape : offset < 6)
      (read : source.val[position.val + offset]? = some octet) :
      (source.val.slice first closing)[position.val - first + offset]? = some octet := by
    have viewed := quoted_byte (source := source) (first := first) (closing := closing) (by omega)
      (by omega) closingInSource read
    rwa [show position.val + offset - first = position.val - first + offset by omega] at viewed
  have slashIn := spanByte 0 (by decide) slash
  have letterIn := spanByte 1 (by decide) letter
  have firstIn := spanByte 2 (by decide) (by simpa only [exactQuad] using read0)
  have secondIn := spanByte 3 (by decide) (by simpa only [exactQuad] using read1)
  have thirdIn := spanByte 4 (by decide) (by simpa only [exactQuad] using read2)
  have fourthIn := spanByte 5 (by decide) (by simpa only [exactQuad] using read3)
  by_cases ascii : code.val ≤ 127
  · have ⟨same, consumed⟩ := decodes.resolve_right (by omega)
    have ending : next.val - first = position.val - first + 6 := by omega
    have zero0 : n0.val = 0 := by rw [same] at ascii; omega
    have zero1 : n1.val = 0 := by rw [same] at ascii; omega
    have low : n2.val ≤ 7 := by rw [same] at ascii; omega
    have sameOctet : (byte code.val).val = 16 * n2.val + n3.val := by
      rw [byte_val, Nat.mod_eq_of_lt (by omega), same]
      omega
    rw [(hex_digit_zero digit0).mp zero0] at firstIn
    rw [(hex_digit_zero digit1).mp zero1] at secondIn
    refine .inl ⟨ascii, ?_⟩
    rw [ending]
    exact .unicode slashIn letterIn firstIn secondIn thirdIn fourthIn digit2 digit3
      (by scalar_tac) sameOctet
  · have unitHigh : 127 < unit.val := by
      rcases decodes with ⟨same, _⟩ | ⟨high, _⟩
      · rw [← same]
        omega
      · omega
    refine .inr ⟨by omega, .unicode (nibble := n2) slashIn letterIn firstIn secondIn thirdIn fourthIn ?_⟩
    by_cases isZero0 : r0 = 48#u8
    · by_cases isZero1 : r1 = 48#u8
      · have zero0 := (hex_digit_zero digit0).mpr isZero0
        have zero1 := (hex_digit_zero digit1).mpr isZero1
        have finalBound := hex_digit_bound digit3
        have high : 7 < n2.val := by omega
        exact .inr (.inr ⟨digit2, by scalar_tac⟩)
      · exact .inr (.inl isZero1)
    · exact .inl isZero0

/-- A successful shared JSON scalar read either agrees with JOSE's decoded
ASCII byte or identifies the first raw bytes that make comparison refuse. -/
theorem scalar_spelling_at (source : Slice U8) (first closing : Nat)
    (closingInSource : closing ≤ source.val.length) : ScalarSpellingAt source first closing := by
  intro position next code spelling firstLe nextLe decoded
  have progress := JsonProtoSpec.scalar_at_progress source position
  rw [decoded, WP.spec_ok] at progress
  obtain ⟨_, _, width, _, positive, consumed⟩ := progress
  have inside : position.val < source.val.length := by omega
  obtain ⟨head, read⟩ : ∃ head : U8, source.val[position.val]? = some head :=
    ⟨source.val[position.val], List.getElem?_eq_getElem inside⟩
  by_cases high : 127#u8 < head
  · exact .inr (utf8_scalar_spelling firstLe nextLe closingInSource decoded read high)
  by_cases slash : head = 92#u8
  · rw [slash] at read
    have sourceFits := source.length_ineq
    obtain ⟨second, advance, secondVal⟩ := JoseCodec.ok_of_spec
      (Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
    change second.val = position.val + 1 at secondVal
    have escaped : lex.escape_at source second = ok (.Ok (next, code, spelling)) := by
      simp only [lex.scalar_at, source_byte read, advance, bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch] at decoded
      exact decoded
    by_cases secondInside : second.val < source.val.length
    · obtain ⟨letter, readLetter⟩ : ∃ letter : U8, source.val[second.val]? = some letter :=
        ⟨source.val[second.val], List.getElem?_eq_getElem secondInside⟩
      have secondRead : source.val[position.val + 1]? = some letter := by rw [← secondVal, readLetter]
      simp only [lex.escape_at, source_byte readLetter, bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch] at escaped
      split at escaped
      · exact .inl (short_escape_spelling firstLe nextLe closingInSource decoded read secondRead .quote)
      · exact .inl (short_escape_spelling firstLe nextLe closingInSource decoded read secondRead .backslash)
      · exact .inl (short_escape_spelling firstLe nextLe closingInSource decoded read secondRead .slash)
      · exact .inl (short_escape_spelling firstLe nextLe closingInSource decoded read secondRead .backspace)
      · exact .inl (short_escape_spelling firstLe nextLe closingInSource decoded read secondRead .tab)
      · exact .inl (short_escape_spelling firstLe nextLe closingInSource decoded read secondRead .newline)
      · exact .inl (short_escape_spelling firstLe nextLe closingInSource decoded read secondRead .formfeed)
      · exact .inl (short_escape_spelling firstLe nextLe closingInSource decoded read secondRead .carriageReturn)
      · exact unicode_escape_spelling firstLe nextLe closingInSource decoded read secondRead
      · cases Result.ok_injective escaped
    · simp [lex.escape_at, JsonProtoSpec.lexerByteOutOfBounds source second (Nat.le_of_not_gt secondInside),
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at escaped
  · have notQuote : head ≠ 34#u8 := by
      intro quote
      rw [quote] at read
      have rejects : lex.scalar_at source position = ok (.Err .Syntax) := by
        simp only [lex.scalar_at, source_byte read, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
        rfl
      rw [rejects] at decoded
      cases Result.ok_injective decoded
    have lower : 32#u8 ≤ head := by
      by_contra low
      have control : head.val ≤ 31 := by scalar_tac
      simp only [lex.scalar_at, source_byte read, bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch] at decoded
      split at decoded
      · exact slash rfl
      · exact notQuote rfl
      · simp [control] at decoded
    exact .inl (literal_scalar_spelling firstLe nextLe closingInSource decoded read lower
      (not_lt.mp high) notQuote slash)

/-- The shared scanner and JOSE agree on the spelling and decoded UTF-8
of every accepted JSON string. -/
theorem scanned_name_spelling {source : Slice U8} {start ending limit : Usize} {spelling : Spelling}
    (scanned : lex.scan_string source start limit = ok (.Ok (ending, spelling))) :
    ∃ first chars, start + 1#usize = ok first ∧ JsonProtoSpec.NameScalars source first chars ∧
      DecodedSpelling (source.val.slice (start.val + 1) (ending.val - 1)) (nameBytes chars) := by
  have bounds := JsonProtoSpec.scan_string_spec source start limit
  rw [scanned, WP.spec_ok] at bounds
  have inSource : ending.val ≤ source.val.length := bounds.2.1
  exact decoded_name_spelling scanned (scalar_spelling_at source _ _ (by omega))

/-- In the shared parser's general mode, a successful string read yields
the exact decoded name and the bytes consumed by JOSE's comparator. -/
theorem parsed_name_spelling {source : Slice U8} {start ending : Usize} {limits : Limits}
    (parsed : parse.string source start limits .Alternate = ok (.Ok ending)) :
    ∃ first chars, start + 1#usize = ok first ∧ JsonProtoSpec.NameScalars source first chars ∧
      DecodedSpelling (source.val.slice (start.val + 1) (ending.val - 1)) (nameBytes chars) := by
  have total := JsonProtoSpec.scan_string_spec source start limits.string_bytes_max
  cases ran : lex.scan_string source start limits.string_bytes_max with
  | vis _ _ => simp [ran] at total
  | div => simp [ran] at total
  | ret output =>
    cases output with
    | Err _ => simp [parse.string, ran, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at parsed
    | Ok pair =>
      obtain ⟨found, spelling⟩ := pair
      have same : found = ending := by
        cases spelling <;>
          simpa [parse.string, ran, parse.check_spelling, core.result.Result.Insts.CoreOpsTry.branch]
            using parsed
      subst found
      exact scanned_name_spelling ran

/-- A stored name span gives the same UTF-8 bytes as the shared index's
name comparator when the parser read that span as a string. -/
theorem parsed_name_matches_index {source : Slice U8} {span : fictionet_proto_json.Span} {limits : Limits}
    {first : Usize} {chars : List Char}
    (parsed : parse.string source span.start limits .Alternate = ok (.Ok span.end))
    (advance : span.start + 1#usize = ok first)
    (indexedName : JsonProtoSpec.NameScalars source first chars) :
    DecodedSpelling (JoseIndexedAgreement.quotedInterior source span) (nameBytes chars) := by
  obtain ⟨decodedFirst, decoded, opens, scannedName, spelling⟩ := parsed_name_spelling parsed
  have sameStart := Result.ok_injective (opens.symm.trans advance)
  subst decodedFirst
  have compares := (JsonProtoSpec.translated_names_equal indexedName indexedName).mpr rfl
  have sameName := (JsonProtoSpec.translated_names_equal indexedName scannedName).mp compares
  rw [sameName]
  exact spelling

end JoseJsonNames
