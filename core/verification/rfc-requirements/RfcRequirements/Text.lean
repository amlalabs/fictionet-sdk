/-! # Reading an RFC's plain text

The requirement map (`RfcRequirements.lean`) takes its list of requirements
from the RFC texts vendored in `rfc/texts/`, never from a hand-made list.
This module turns a text into that list, in one of three ways:

* **Tagged** (RFC 9293): requirements carry their own IDs, `(MUST-n)`,
  `(SHLD-n)` or `(MAY-n)`. A requirement is an ID; its text is a sentence
  of the body (Appendix B, the summary table, left out) that carries the
  tag, or, for an ID only the summary table names, its row's Feature cell.
* **Table** (RFC 1122): the requirements summary tables. A requirement is a
  table row whose SECTION column is filled and whose MUST, SHOULD,
  SHOULD NOT or MUST NOT column holds an `x` (rows marked only MAY are
  left out). Its ID is `table <s> row <n>`, the `n`-th row with a SECTION
  in the table of section `s`.
* **Sentences** (every other RFC): a requirement is a sentence holding a
  keyword. The keywords are the upper-case BCP 14 words MUST, SHALL,
  SHOULD, REQUIRED and RECOMMENDED (each with its NOT form), or, for an RFC
  written before BCP 14, the words must, shall and should in any case. Its
  ID is `§<section> s<n>`: the `n`-th sentence of the section's own text
  (subsections count their own), or `s<n>` in an RFC without numbered
  sections. MAY and OPTIONAL alone do not make a requirement.

## How the text is cut

Pages are the parts between form feeds. Each page after the first loses its
header (the first block of non-blank lines) and every page its footer (the
last non-blank line, when it holds `[Page`). A heading is a line with no dot
leader (`....` or `. . .`) that starts in column 0 with a section number
holding a dot (`3.`, `3.1`, `3.1.`, `A.`, `A.1.`) or with `Appendix X`, then
text; or an indented section number followed by a title in capitals, or an
indented `GLOSSARY` or `REFERENCES` alone (RFC 791's centered headings).
Paragraphs are runs of non-blank lines; a heading ends one, and a blank line
does unless the paragraph so far ends in a letter, a comma or a semicolon (a
sentence cut by a list). A paragraph is cut into sentences after a word
ending in `.`, `?` or `!` (before closing brackets and quotes) when the next
word starts with a capital letter, a digit, `(` or a quote, except after the
abbreviations listed in `abbreviations` and single-letter initials, and
never before an RFC 9293 tag such as `(MUST-5)`. A sentence's text is its words joined by single spaces.
-/

namespace RfcRequirements

/-- One requirement as the text gives it. -/
structure Req where
  id : String
  /-- The section that holds it (`front` before the first heading, empty
  in an RFC without numbered sections). -/
  section_ : String
  /-- The verbatim text: the sentence or the row, whitespace runs as one
  space. -/
  quote : String
  deriving Inhabited, Repr

/-- The words of a string: maximal runs of non-whitespace characters. -/
def words (s : String) : List String :=
  (s.split Char.isWhitespace).toList.map (·.toString) |>.filter (· ≠ "")

/-- `s` with every whitespace run made one space, and trimmed. -/
def squash (s : String) : String := " ".intercalate (words s)

/-- A line is blank when it holds only whitespace. -/
def blank (line : String) : Bool := line.all Char.isWhitespace

/-- The lines of a page without its header (pages after the first) and its
footer. -/
def pageLines (first : Bool) (page : String) : List String := Id.run do
  let mut ls := (page.splitOn "\n").map (fun l => l.replace "\r" "")
  -- Footer: the last non-blank line, when it names the page.
  let rev := ls.reverse.dropWhile blank
  ls := match rev with
    | last :: rest => if (last.splitOn "[Page").length > 1 then rest.reverse else ls
    | [] => ls
  unless first do
    -- Header: the first block of non-blank lines.
    ls := (ls.dropWhile blank).dropWhile (fun l => !blank l)
  return ls

/-- The body lines of a text: pages joined without headers and footers. -/
def bodyLines (text : String) : List String :=
  match text.splitOn "\x0c" with
  | [] => []
  | p :: ps => pageLines true p ++ ps.flatMap (pageLines false)

/-- `t` is a section number: `3`, `3.1`, `3.1.`, `A.`, `A.1`, `A.1.`. -/
def sectionNumber (t : String) : Bool :=
  let parts := (if t.endsWith "." then (t.dropEnd 1).toString else t).splitOn "."
  match parts with
  | [] => false
  | p :: ps =>
    let digits (q : String) := !q.isEmpty && q.length ≤ 3 && q.all Char.isDigit
    let letter := p.length == 1 && p.all Char.isUpper && (t.endsWith "." || !ps.isEmpty)
    (digits p || letter) && ps.all digits

/-- The words of a heading's title are all capitals (RFC 791's centered
headings, `1.  INTRODUCTION`). -/
def capitals (ws : List String) : Bool :=
  !ws.isEmpty && ws.all (fun w => w.all (fun c => c.isUpper || c == '-' || c == '&' || c == ','))

/-- The section a heading line opens, or none when the line is no heading. -/
def heading? (line : String) : Option String :=
  if line.isEmpty then none
  else if (line.splitOn "....").length > 1 || (line.splitOn ". . .").length > 1 then none
  else
    let ws := words line
    let col0 := !line.front.isWhitespace
    match ws with
    | a :: t :: rest =>
      let t' := if t.endsWith "." || t.endsWith ":" then (t.dropEnd 1).toString else t
      if col0 && (a == "Appendix" || a == "APPENDIX") && !rest.isEmpty &&
          t'.length == 1 && t'.all Char.isUpper then some t'
      else if sectionNumber a && (a.splitOn ".").length > 1 && t.front.isAlpha &&
          (col0 || capitals (t :: rest)) then
        some (if a.endsWith "." then (a.dropEnd 1).toString else a)
      else none
    | [w] => if !col0 && (w == "GLOSSARY" || w == "REFERENCES") then some w else none
    | _ => none

/-- Words after which a sentence does not end. -/
def abbreviations : List String :=
  ["e.g.", "i.e.", "E.g.", "I.e.", "cf.", "Cf.", "vs.", "al.", "Fig.", "Sec.", "No.",
    "Ref.", "resp.", "approx.", "Mr.", "Dr."]

/-- `w` without leading or trailing characters in `cs`. -/
def strip (cs : List Char) (w : String) : String :=
  String.ofList ((w.toList.dropWhile (· ∈ cs)).reverse.dropWhile (· ∈ cs)).reverse

/-- An RFC 9293 requirement ID within a word, such as `MUST-18` in
`(MUST-18),`. -/
def tagOf? (w : String) : Option String :=
  let core := strip ['(', ')', ',', '.', ';', ':', '"', '['] w
  let ok (p : String) :=
    core.startsWith p && core.length > p.length && (core.drop p.length).all Char.isDigit
  if ok "MUST-" || ok "SHLD-" || ok "MAY-" then some core else none

/-- Whether a sentence ends after `w`, with `next` the following word. -/
def endsSentence (w next : String) : Bool :=
  let closing := ['"', ')', '\'', ']']
  let w' := String.ofList (w.toList.reverse.dropWhile (· ∈ closing)).reverse
  let stop := w'.endsWith "." || w'.endsWith "?" || w'.endsWith "!"
  let initial := (strip ['('] w').length == 2 && (strip ['('] w').front.isUpper
  let n := next.front
  stop && !abbreviations.contains w' && !initial &&
    (n.isUpper || n.isDigit || n == '(' || n == '"' || n == '\'') &&
    (tagOf? next).isNone

/-- A paragraph's words cut into sentences. -/
def sentencesOf (ws : List String) : List (List String) := Id.run do
  let mut out : Array (List String) := #[]
  let mut cur : Array String := #[]
  let arr := ws.toArray
  for i in [0:arr.size] do
    cur := cur.push arr[i]!
    if h : i + 1 < arr.size then
      if endsSentence arr[i]! arr[i + 1] then
        out := out.push cur.toList
        cur := #[]
  if !cur.isEmpty then out := out.push cur.toList
  return out.toList

/-- One sentence of the text, with its section and its index in the section. -/
structure Sentence where
  section_ : String
  index : Nat
  text : String
  words : List String
  deriving Inhabited

/-- The sentences of a text, in order. -/
def sentences (text : String) : Array Sentence := Id.run do
  let mut out : Array Sentence := #[]
  let mut sec := "front"
  let mut count := 0
  let mut para : Array String := #[]
  let flush := fun (out : Array Sentence) (sec : String) (count : Nat) (para : Array String) =>
    (sentencesOf para.toList).foldl
      (fun (acc : Array Sentence × Nat) ws =>
        let n := acc.2 + 1
        (acc.1.push { section_ := sec, index := n, text := " ".intercalate ws, words := ws }, n))
      (out, count)
  for line in bodyLines text do
    if let some s := heading? line then
      (out, count) := flush out sec count para
      para := #[]
      sec := s
      count := 0
    else if blank line then
      -- A paragraph that stops mid-sentence (its last character a letter,
      -- a comma or a semicolon, as before a list) runs on.
      let last := (para.back?.getD ".").back
      unless last.isAlpha || last == ',' || last == ';' do
        (out, count) := flush out sec count para
        para := #[]
    else
      para := para ++ (words line).toArray
  (out, count) := flush out sec count para
  return out

/-- The keywords of the sentence scan. -/
def keyword (upper : Bool) (w : String) : Bool :=
  let core := strip ['(', ')', ',', '.', ';', ':', '"', '\'', '[', ']', '-', '/'] w
  if upper then ["MUST", "SHALL", "SHOULD", "REQUIRED", "RECOMMENDED"].contains core
  else ["must", "shall", "should"].contains core.toLower

/-- `s` is section `p` or one of its subsections. -/
def underSection (s p : String) : Bool := s == p || s.startsWith (p ++ ".")

/-- Whether a document has numbered sections. -/
def numbered (ss : Array Sentence) : Bool := ss.any (·.section_ != "front")

/-- The requirements of a text found by sentence scan. -/
def sentenceReqs (text : String) (upper : Bool) (secs : List String) : Array Req := Id.run do
  let ss := sentences text
  let num := numbered ss
  let mut out := #[]
  for s in ss do
    unless s.words.any (keyword upper) do continue
    unless secs.isEmpty || secs.any (underSection s.section_ ·) do continue
    let id := if num then s!"§{s.section_} s{s.index}" else s!"s{s.index}"
    out := out.push { id, section_ := if num then s.section_ else "", quote := s.text }
  return out

/-- RFC 9293's summary table (Appendix B): each row's ID and its Feature
text, the words of the Feature cell on the row's lines joined. A row starts
at a line whose ReqID cell holds an ID and ends at the next rule line. -/
def tagRows (text : String) : List (String × String) := Id.run do
  let mut out : Array (String × String) := #[]
  let mut cur : Option (String × Array String) := none
  let mut inB := false
  for line in bodyLines text do
    if let some s := heading? line then inB := underSection s "B"
    unless inB do continue
    let t := squash line
    if t.startsWith "+" then
      if let some (id, ws) := cur then out := out.push (id, " ".intercalate ws.toList)
      cur := none
    else if t.startsWith "|" then
      match (t.splitOn "|").map squash with
      | _ :: feature :: rid :: _ =>
        match tagOf? rid with
        | some id =>
          if let some (id', ws) := cur then out := out.push (id', " ".intercalate ws.toList)
          cur := some (id, (words feature).toArray)
        | none =>
          if let some (id, ws) := cur then cur := some (id, ws ++ (words feature).toArray)
      | _ => pure ()
  return out.toList

/-- The requirements of RFC 9293's tagged form: one per (ID, sentence) of
the body; an ID of the summary table (Appendix B) that no sentence of the
body carries is one requirement whose text is its row's Feature. Also
returns the IDs of the table. -/
def taggedReqs (text : String) : Array Req × List String := Id.run do
  let mut body := #[]
  for s in sentences text do
    if underSection s.section_ "B" then continue
    for t in s.words.filterMap tagOf? |>.eraseDups do
      body := body.push { id := t, section_ := s.section_, quote := s.text }
  let rows := tagRows text
  for (id, feature) in rows do
    unless body.any (·.id == id) do
      body := body.push { id, section_ := "B", quote := feature }
  return (body, rows.map (·.1))

/-- The cells of a table line split on `|`. -/
def cells (line : String) : List String := line.splitOn "|"

/-- The requirements of RFC 1122's summary tables in the given sections. -/
def tableReqs (text : String) (secs : List String) : Except String (Array Req) := do
  let lines := (bodyLines text).toArray
  let mut out := #[]
  for sec in secs do
    -- The table's heading: an indented line `<sec>  ... SUMMARY`, not the
    -- table of contents (no dot leader).
    let isHead := fun (l : String) =>
      match words l with
      | t :: _ => t == sec && (l.splitOn "SUMMARY").length > 1 && (l.splitOn "..").length == 1
      | [] => false
    let some start := (List.range lines.size).find? (fun i => isHead lines[i]!)
      | throw s!"no summary table heading for section {sec}"
    let indent := (lines[start]!.toList.takeWhile (· == ' ')).length
    let mut row := 0
    for i in [start + 1:lines.size] do
      let l := lines[i]!
      let ind := (l.toList.takeWhile (· == ' ')).length
      -- The table ends at the next heading at its level or above.
      if !blank l && ind ≤ indent && (l.splitOn "|").length == 1 then
        if let t :: _ := words l then
          if sectionNumber t then break
      match cells l with
      | feature :: sec' :: m :: s :: _may :: sn :: mn :: _ =>
        let section_ := squash sec'
        if section_.isEmpty || section_ == "SECTION" || squash feature == "FEATURE" then continue
        row := row + 1
        let x (c : String) := squash c == "x"
        if x m || x s || x sn || x mn then
          out := out.push { id := s!"table {sec} row {row}", section_, quote := squash l }
      | _ => pure ()
  return out

end RfcRequirements
