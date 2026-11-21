module

import StructuredFields

namespace StructuredFields

/- States no RFC rule: test helper: parses a field value written as a string. -/
private def read (kind : Kind) (wire : String) : Option Field := parse kind wire.toList
/- States no RFC rule: test helper: an Item with no parameters. -/
private def plain (value : Bare) : Item := ⟨value, []⟩
/- States no RFC rule: test helper: a Token bare item. -/
private def tok (value : String) : Bare := .token value.toList
/- States no RFC rule: test helper: one parameter. -/
private def param (key : String) (value : Bare) : Key × Bare := (key.toList, value)
/- States no RFC rule: test helper: one dictionary member. -/
private def entryItem (key : String) (value : Bare) : Key × Member := (key.toList, .item (plain value))

theorem listExample : read .list "sugar, tea, rum" =
    some (.list (["sugar", "tea", "rum"].map fun t => .item (plain (tok t)))) := by decide +kernel

theorem innerExample : read .list "(\"foo\"; a=1;b=2);lvl=5, (\"bar\" \"baz\");lvl=1" =
    some (.list [
      .inner [⟨.string "foo".toList, [param "a" (.integer 1), param "b" (.integer 2)]⟩]
        [param "lvl" (.integer 5)],
      .inner [plain (.string "bar".toList), plain (.string "baz".toList)]
        [param "lvl" (.integer 1)]]) := by decide +kernel

theorem emptyInnerExample : read .list "(\"foo\" \"bar\"), (\"baz\"), (\"bat\" \"one\"), ()" =
    some (.list ([ ["foo", "bar"], ["baz"], ["bat", "one"], [] ].map fun values =>
      .inner (values.map fun s => plain (.string s.toList)) [])) := by decide +kernel

theorem dictExample : read .dictionary "rating=1.5, feelings=(joy sadness)" =
    some (.dictionary [entryItem "rating" (.decimal 1500),
      ("feelings".toList, .inner [plain (tok "joy"), plain (tok "sadness")] [])]) := by decide +kernel

theorem dictTrueExample : read .dictionary "a=?0, b, c; foo=bar" = some (.dictionary [
    entryItem "a" (.boolean false), entryItem "b" (.boolean true),
    ("c".toList, .item ⟨.boolean true, [param "foo" (tok "bar")]⟩)]) := by decide +kernel

theorem parameterTrueExample : read .item "1; a; b=?0" =
    some (.item ⟨.integer 1, [param "a" (.boolean true), param "b" (.boolean false)]⟩) := by decide +kernel

theorem minimumKeyLength :
    let name := List.replicate 64 'a'
    parse .item ('1' :: ';' :: name) = some (.item ⟨.integer 1, [(name, .boolean true)]⟩) ∧
    parse .dictionary name = some (.dictionary [(name, .item (plain (.boolean true)))]) := by decide +kernel

theorem bareExamples :
    read .item "42" = some (.item (plain (.integer 42))) ∧
    read .item "4.5" = some (.item (plain (.decimal 4500))) ∧
    read .item "\"hello world\"" = some (.item (plain (.string "hello world".toList))) ∧
    read .item "foo123/456" = some (.item (plain (tok "foo123/456"))) ∧
    read .item ":cHJldGVuZCB0aGlzIGlzIGJpbmFyeSBjb250ZW50Lg==:" =
      some (.item (plain (.bytes "pretend this is binary content.".toUTF8.data.toList))) ∧
    read .item "?1" = some (.item (plain (.boolean true))) ∧
    read .item "@1659578233" = some (.item (plain (.date 1659578233))) ∧
    read .item "%\"This is intended for display to %c3%bcsers.\"" =
      some (.item (plain (.display "This is intended for display to üsers."))) := by decide +kernel

theorem duplicateReplacement : read .dictionary "a=1;p=?0;p=?1, b=3, a=2;x=0;y=1;x=2" =
    some (.dictionary [("a".toList, .item ⟨.integer 2, [param "x" (.integer 2), param "y" (.integer 1)]⟩),
      entryItem "b" (.integer 3)]) := by decide +kernel

theorem duplicateCanonical :
    (read .dictionary "a=?1;x=?1, b=3, a=?1;x=?1;y=1;x=?1" >>= serialize) =
      some "a;x;y=1, b=3".toList := by
  have h : read .dictionary "a=?1;x=?1, b=3, a=?1;x=?1;y=1;x=?1" = some (.dictionary [
    ("a".toList, .item ⟨.boolean true, [param "x" (.boolean true), param "y" (.integer 1)]⟩),
    entryItem "b" (.integer 3)]) := by decide +kernel
  rw [h]
  decide +kernel

theorem byteTolerance :
    read .item ":Zh:" = some (.item (plain (.bytes [102]))) ∧
    read .item ":Zg=:" = some (.item (plain (.bytes [102]))) ∧
    (read .item ":Zh:" >>= serialize) = some ":Zg==:".toList := by decide +kernel

theorem numericBoundaries :
    read .item "-999999999999999" = some (.item (plain (.integer (-999999999999999)))) ∧
    read .item "-999999999999.999" = some (.item (plain (.decimal (-999999999999999)))) ∧
    read .item "@-62135596800" = some (.item (plain (.date (-62135596800)))) ∧
    read .item "@253402214400" = some (.item (plain (.date 253402214400))) := by decide +kernel

theorem roundingExamples :
    roundDecimal 12345 4 = 1234 ∧ roundDecimal 12355 4 = 1236 ∧
    roundDecimal (-12355) 4 = -1236 ∧
    serializeDecimal (roundDecimal 9999999999999995 4) = none := by decide +kernel

theorem rejected :
    ["+1", "-", "0000000000000000", "0000000000000.0", "1.", "1.0000", "\"bad\\n\"", "\"unterminated",
      ":Zg===:", ":Z\ng==:", ":Z_==:", ":A:", "?2", "@1.0", "%\"%C3%BC\"", "%\"%ed%a0%80\"",
      "%\"%c0%80\"", "%\"%ff\"", "\t42", "42\t", "42; A=1", "42;\tp", "42 trailing"].all
        (fun w => (read .item w).isNone) = true ∧
    ["a,", "a, \t", "(a\tb)", "((a))", "\ta", "a, ,b"].all (fun w => (read .list w).isNone) = true ∧
    ["a =1", "A=1", "a= 1", "a,", "a==(1)"].all (fun w => (read .dictionary w).isNone) = true := by decide +kernel

theorem nonAsciiWire :
    read .item "\"é\"" = none ∧
    read .list "token, %\"é\"" = none ∧
    read .dictionary "key=%\"é\"" = none ∧
    read .dictionary "key=%\"%c3%a9\"" =
      some (.dictionary [entryItem "key" (.display "é")]) := by decide +kernel

theorem combinesOneLocation :
    parseBytes .dictionary (combine .header "Example-Dict".toList [
      ⟨.header, "example-dict".toList, "foo=1".toUTF8.data.toList⟩,
      ⟨.trailer, "example-dict".toList, "foo=9".toUTF8.data.toList⟩,
      ⟨.header, "other".toList, "baz=0".toUTF8.data.toList⟩,
      ⟨.header, "EXAMPLE-DICT".toList, "bar=2".toUTF8.data.toList⟩]) =
    some (.dictionary [entryItem "foo" (.integer 1), entryItem "bar" (.integer 2)]) := by decide +kernel

/- States no RFC rule: test value: the RFC 9651 4.2 Example-String field split over two lines. -/
private def splitString : List FieldLine :=
  [⟨.header, "example-string".toList, "\"foo".toUTF8.data.toList⟩,
   ⟨.header, "example-string".toList, "bar\"".toUTF8.data.toList⟩]

theorem splitString_combined :
    Receiving .item .header "example-string".toList splitString
      (.accepted (.item (plain (.string "foo, bar".toList)))) := by
  apply Receiving.accepted
  unfold Parses
  decide +kernel

theorem splitString_earlyFailure :
    Receiving .item .header "example-string".toList splitString .ignored := by
  apply Receiving.ignored
  apply ReceiveFailure.perLine
  · decide +kernel
  · refine ⟨"\"foo".toUTF8.data.toList, ?_, ?_⟩ <;> decide +kernel

end StructuredFields
