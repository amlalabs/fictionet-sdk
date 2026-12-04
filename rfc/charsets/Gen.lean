/-!
# Table generator

Writes the files under `rfc/charsets/Charsets/Data/` from the published data
files. Run it from the SDK's top folder, the folder of its Lake package, as

    lake exe charsetsgen <source directory>

The source directory holds these files, unchanged from their publishers:

* `UnicodeData-3.0.0.txt`, `UnicodeData-3.2.0.txt`, `UnicodeData-4.0.0.txt`,
  `CompositionExclusions-3.2.0.txt` and `NormalizationTest-3.2.0.txt`, from
  `https://www.unicode.org/Public/3.0-Update/`, `3.2-Update/` and `4.0-Update/`;
* `rfc3454.txt` and `rfc4518.txt`, from `https://www.rfc-editor.org/rfc/`.

Each generated file names its sources with their SHA-256, computed here from
the bytes read. The generator copies and regroups; it decides nothing. Every
property the specification needs of a table (order, agreement between tables)
is proved in Lean from the generated definitions.
-/

namespace Gen

/-! ## SHA-256 (FIPS 180-4), to name the exact source files -/

def k256 : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

def hexDigit (n : Nat) : Char := "0123456789abcdef".toList.getD n '0'

def hex32 (x : UInt32) : String :=
  String.ofList ((List.range 8).map fun i => hexDigit (x.toNat / 16 ^ (7 - i) % 16))

def sha256 (data : ByteArray) : String := Id.run do
  let mut msg := data.push 0x80
  while msg.size % 64 != 56 do
    msg := msg.push 0
  let bits := data.size * 8
  for i in [0:8] do
    msg := msg.push (UInt8.ofNat (bits / 256 ^ (7 - i) % 256))
  let mut h : Array UInt32 := #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
  for blk in [0:msg.size / 64] do
    let mut w : Array UInt32 := Array.mkEmpty 64
    for t in [0:16] do
      let o := blk * 64 + t * 4
      w := w.push ((msg[o]!.toUInt32 <<< 24) ||| (msg[o + 1]!.toUInt32 <<< 16) |||
        (msg[o + 2]!.toUInt32 <<< 8) ||| msg[o + 3]!.toUInt32)
    for t in [16:64] do
      let s0 := rotr w[t - 15]! 7 ^^^ rotr w[t - 15]! 18 ^^^ (w[t - 15]! >>> 3)
      let s1 := rotr w[t - 2]! 17 ^^^ rotr w[t - 2]! 19 ^^^ (w[t - 2]! >>> 10)
      w := w.push (w[t - 16]! + s0 + w[t - 7]! + s1)
    let mut a := h[0]!
    let mut b := h[1]!
    let mut c := h[2]!
    let mut d := h[3]!
    let mut e := h[4]!
    let mut f := h[5]!
    let mut g := h[6]!
    let mut hh := h[7]!
    for t in [0:64] do
      let t1 := hh + (rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25) + ((e &&& f) ^^^ ((~~~ e) &&& g)) +
        k256[t]! + w[t]!
      let t2 := (rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22) + ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
      hh := g
      g := f
      f := e
      e := d + t1
      d := c
      c := b
      b := a
      a := t1 + t2
    h := #[h[0]! + a, h[1]! + b, h[2]! + c, h[3]! + d, h[4]! + e, h[5]! + f, h[6]! + g, h[7]! + hh]
  return String.join (h.toList.map hex32)

/-! ## Reading text -/

/-- A source file: its name, where it is published, its hash and its lines.
Octets above 127 occur only in comments and are read as `?`. -/
structure Source where
  name : String
  url : String
  hash : String
  lines : List String

def readSource (dir : System.FilePath) (name url : String) : IO Source := do
  let bytes ← IO.FS.readBinFile (dir / name)
  let text := String.ofList (bytes.toList.map fun b => if b < 128 then Char.ofNat b.toNat else '?')
  return { name, url := url ++ name, hash := sha256 bytes, lines := text.splitOn "\n" }

def trim (s : String) : String :=
  let blank := fun (c : Char) => c == ' ' || c == '\t' || c == '\r' || c == '\x0c'
  String.ofList ((s.toList.dropWhile blank).reverse.dropWhile blank).reverse

def words (s : String) : List String := (s.splitOn " ").map trim |>.filter (· ≠ "")

/-- The value of four to six upper-case hexadecimal digits, the form every
source uses for a code point. -/
def codePoint? (s : String) : Option Nat :=
  let cs := s.toList
  if 4 ≤ cs.length && cs.length ≤ 6 &&
      cs.all (fun c => ('0' ≤ c && c ≤ '9') || ('A' ≤ c && c ≤ 'F')) then
    some (cs.foldl (fun n c => 16 * n + (if c ≤ '9' then c.toNat - 48 else c.toNat - 55)) 0)
  else none

/-- `XXXX` or `XXXX-YYYY`. -/
def range? (s : String) : Option (Nat × Nat) :=
  match s.splitOn "-" with
  | [a] => (codePoint? a).map fun x => (x, x)
  | [a, b] => do
    let x ← codePoint? a
    let y ← codePoint? b
    pure (x, y)
  | _ => none

def codePoints? (s : String) : Option (List Nat) := (words s).mapM codePoint?

/-! ## The Unicode Character Database -/

/-- One line of `UnicodeData.txt`, or one First/Last pair: the code points it
covers, general category, canonical combining class and decomposition field. -/
structure UcdRow where
  lo : Nat
  hi : Nat
  category : String
  combiningClass : Nat
  decomposition : String

def endsWith (s suffix : String) : Bool :=
  let a := s.toList
  let b := suffix.toList
  a.drop (a.length - b.length) == b

def readUcd (src : Source) : Except String (Array UcdRow) := do
  let mut rows : Array UcdRow := #[]
  let mut first : Option Nat := none
  for line in src.lines do
    if trim line == "" then continue
    match line.splitOn ";" with
    | code :: name :: category :: cls :: _ :: decomposition :: _ =>
      let some cp := codePoint? code | throw s!"{src.name}: code point {code}"
      let some cc := cls.toNat? | throw s!"{src.name}: combining class {cls}"
      if endsWith name ", First>" then
        first := some cp
      else if endsWith name ", Last>" then
        let some lo := first | throw s!"{src.name}: Last without First at {code}"
        rows := rows.push ⟨lo, cp, category, cc, decomposition⟩
        first := none
      else
        rows := rows.push ⟨cp, cp, category, cc, decomposition⟩
    | _ => throw s!"{src.name}: line {line}"
  return rows

/-- Join ranges that touch; the input is in ascending order. -/
def mergeRanges (rs : List (Nat × Nat)) : List (Nat × Nat) :=
  (rs.foldl (fun (acc : List (Nat × Nat)) r =>
    match acc with
    | (lo, hi) :: rest => if hi + 1 == r.1 then (lo, r.2) :: rest else r :: acc
    | [] => [r]) []).reverse

/-- Every code point with an entry, surrogates excluded. -/
def assigned (rows : Array UcdRow) : List (Nat × Nat) :=
  mergeRanges ((rows.toList.filter (·.category ≠ "Cs")).map fun r => (r.lo, r.hi))

/-- Nonzero canonical combining classes, by code point. -/
def combiningClasses (rows : Array UcdRow) : List (Nat × Nat) :=
  (rows.toList.filter (·.combiningClass ≠ 0)).flatMap fun r =>
    (List.range (r.hi + 1 - r.lo)).map fun i => (r.lo + i, r.combiningClass)

/-- The decomposition mappings: code point, whether the mapping is a
compatibility mapping (it carries a `<tag>`), and the mapping. -/
def decompositions (name : String) (rows : Array UcdRow) :
    Except String (List (Nat × Bool × List Nat)) :=
  (rows.toList.filter (·.decomposition ≠ "")).mapM fun r => do
    let ws := words r.decomposition
    let compat := match ws with
      | w :: _ => w.toList.head? == some '<'
      | [] => false
    let some mapping := (if compat then ws.drop 1 else ws).mapM codePoint?
      | throw s!"{name}: decomposition {r.decomposition}"
    pure (r.lo, compat, mapping)

/-- The code points listed in `CompositionExclusions.txt`. -/
def exclusions (src : Source) : List Nat :=
  src.lines.filterMap fun line =>
    match words ((line.splitOn "#").headD "") with
    | w :: _ => codePoint? w
    | [] => none

/-! ## The RFC tables -/

/-- The lines between the start and end markers of a table of RFC 3454. -/
def rfcTable (src : Source) (table : String) : Except String (List String) := do
  let start := s!"----- Start Table {table} -----"
  let stop := s!"----- End Table {table} -----"
  let after := (src.lines.dropWhile (trim · ≠ start)).drop 1
  if after.isEmpty then throw s!"{src.name}: no table {table}"
  if !after.any (trim · == stop) then throw s!"{src.name}: table {table} has no end"
  return after.takeWhile (trim · ≠ stop)

/-- The ranges of a table whose lines are `XXXX` or `XXXX-YYYY`, with an
optional `; comment`. Page headers and footers start with a word that is not
a code point and are passed over. -/
def rfcRanges (ls : List String) : List (Nat × Nat) :=
  ls.filterMap fun line => range? (trim ((line.splitOn ";").headD ""))

/-- The mappings of a table whose lines are `XXXX; YYYY ZZZZ; comment`. -/
def rfcMappings (ls : List String) : List (Nat × List Nat) :=
  ls.filterMap fun line =>
    match line.splitOn ";" with
    | key :: mapping :: _ => do
      let k ← codePoint? (trim key)
      let m ← codePoints? mapping
      pure (k, m)
    | _ => none

/-- RFC 4518 Appendix A: the lines made only of code points and ranges. -/
def combiningMarks (src : Source) : Except String (List (Nat × Nat)) := do
  let body := (src.lines.dropWhile (trim · ≠ "Appendix A.  Combining Marks")).drop 1
  let body := body.takeWhile (trim · ≠ "Appendix B.  Substrings Matching")
  if body.isEmpty then throw s!"{src.name}: no Appendix A"
  return (body.filterMap fun line =>
    let ws := words line
    if ws.isEmpty then none else ws.mapM range?).flatten

/-- The source and compatibility-composed columns of each test line. -/
def normalizationTests (src : Source) : List (List Nat × List Nat) :=
  src.lines.filterMap fun line =>
    match line.splitOn ";" with
    | c1 :: _ :: _ :: c4 :: _ :: _ => do
      let a ← codePoints? c1
      let b ← codePoints? c4
      pure (a, b)
    | _ => none

/-! ## Writing Lean -/

def hex (n : Nat) : String :=
  let rec go : Nat → Nat → List Char → List Char
    | 0, _, acc => acc
    | fuel + 1, n, acc =>
      if n < 16 then hexDigit n :: acc else go fuel (n / 16) (hexDigit (n % 16) :: acc)
  "0x" ++ (String.ofList (go 8 n [])).toUpper

def hexList (l : List Nat) : String := "[" ++ ", ".intercalate (l.map hex) ++ "]"

/-- A list literal, wrapped to lines of about 100 characters. -/
def listLiteral (indent : String) (items : List String) : String := Id.run do
  let mut out := "["
  let mut width := 1
  let mut firstItem := true
  for item in items do
    if !firstItem then
      out := out ++ ","
      width := width + 1
    if width + item.length + 1 > 100 - indent.length then
      out := out ++ "\n" ++ indent ++ " "
      width := 1
    else if !firstItem then
      out := out ++ " "
      width := width + 1
    out := out ++ item
    width := width + item.length
    firstItem := false
  return out ++ "]"

def rangesLiteral (rs : List (Nat × Nat)) : String :=
  listLiteral "  " (rs.map fun (a, b) => s!"({hex a}, {hex b})")

/-- Group entries by page (code point divided by 256); the input is in
ascending order of code point. -/
def pages {α : Type} (entries : List (Nat × α)) : List (Nat × List (Nat × α)) :=
  ((entries.foldl (fun (acc : List (Nat × List (Nat × α))) e =>
    match acc with
    | (p, es) :: rest => if p == e.1 / 256 then (p, e :: es) :: rest else (e.1 / 256, [e]) :: acc
    | [] => [(e.1 / 256, [e])]) []).map fun (p, es) => (p, es.reverse)).reverse

def pagedLiteral {α : Type} (value : α → String) (entries : List (Nat × α)) : String :=
  "[\n  " ++ ",\n  ".intercalate ((pages entries).map fun (p, es) =>
    s!"({hex p}, " ++ listLiteral "   " (es.map fun (k, v) => s!"({hex k}, {value v})") ++ ")") ++ "]"

def chunks {α : Type} (n : Nat) (l : List α) : List (List α) :=
  let rec go : Nat → List α → List (List α)
    | 0, _ => []
    | _, [] => []
    | fuel + 1, l => l.take n :: go fuel (l.drop n)
  go (l.length + 1) l

def header (title : String) (body : String) (sources : List Source) : String :=
  "import Charsets.Table\n\n/-!\n# " ++ title ++ "\n\n" ++ body ++ "\n\n" ++
  "Generated file; do not edit. Generator: `Gen.lean` in this package, run as\n" ++
  "`lake exe charsetsgen <source directory>`. Sources, as published:\n\n" ++
  String.join (sources.map fun s =>
    s!"* `{s.name}`\n  {s.url}\n  SHA-256 {s.hash}\n") ++ "-/\n"

def definition (doc name type value : String) : String :=
  s!"\n/-- {doc} -/\ndef {name} : {type} :=\n  {value}\n"

/-- A paged table as definitions. Each page's entries go in parts of at most
48, one definition each (`<name>Part<i>`, numbered across the table), and
the table joins each page's parts: one literal of hundreds of entries is
too deep for the compiler. -/
def pagedParts {α : Type} (doc name alpha : String) (value : α → String)
    (entries : List (Nat × α)) : String := Id.run do
  let mut defs := ""
  let mut table : List String := []
  let mut i := 0
  for (p, es) in pages entries do
    let mut names : List String := []
    for part in chunks 48 es do
      let partName := s!"{name}Part{i}"
      defs := defs ++ definition s!"Entries of `{name}`, page {hex p}." partName
        s!"List (Nat × ({alpha}))"
        (listLiteral "  " (part.map fun (k, v) => s!"({hex k}, {value v})"))
      names := names ++ [partName]
      i := i + 1
    table := table ++ [s!"({hex p}, " ++ " ++ ".intercalate names ++ ")"]
  return defs ++
    definition doc name s!"Paged ({alpha})" ("[" ++ ",\n  ".intercalate table ++ "]")

end Gen

open Gen in
def main (args : List String) : IO UInt32 := do
  let [dir] := args
    | IO.eprintln "usage: charsetsgen <source directory>"; return 1
  let unicode := "https://www.unicode.org/Public/"
  let rfc := "https://www.rfc-editor.org/rfc/"
  let ud30 ← readSource dir "UnicodeData-3.0.0.txt" (unicode ++ "3.0-Update/")
  let ud32 ← readSource dir "UnicodeData-3.2.0.txt" (unicode ++ "3.2-Update/")
  let ud40 ← readSource dir "UnicodeData-4.0.0.txt" (unicode ++ "4.0-Update/")
  let ce32 ← readSource dir "CompositionExclusions-3.2.0.txt" (unicode ++ "3.2-Update/")
  let nt32 ← readSource dir "NormalizationTest-3.2.0.txt" (unicode ++ "3.2-Update/")
  let r3454 ← readSource dir "rfc3454.txt" rfc
  let r4518 ← readSource dir "rfc4518.txt" rfc
  let result : Except String (List (String × String)) := do
    let rows30 ← readUcd ud30
    let rows32 ← readUcd ud32
    let rows40 ← readUcd ud40
    let decomp ← decompositions ud32.name rows32
    let a1 ← rfcTable r3454 "A.1"
    let b2 ← rfcTable r3454 "B.2"
    let c3 ← rfcTable r3454 "C.3"
    let c4 ← rfcTable r3454 "C.4"
    let c5 ← rfcTable r3454 "C.5"
    let c8 ← rfcTable r3454 "C.8"
    let marks ← combiningMarks r4518
    let ucs :=
      header "Assigned code positions of ISO/IEC 10646"
        ("Every code position with an entry in the Unicode Character Database of the\n" ++
         "version whose repertoire the edition of ISO/IEC 10646 shares, as closed\n" ++
         "ranges in ascending order. Surrogate positions are left out. Control,\n" ++
         "format and private use positions have entries and are included.")
        [ud30, ud32, ud40] ++
      "\nnamespace Charsets.Data\n" ++
      definition "Unicode 3.0.0, the repertoire of ISO/IEC 10646-1:2000."
        "assigned30" "Ranges" (rangesLiteral (assigned rows30)) ++
      definition "Unicode 3.2.0, the repertoire RFC 3454 and RFC 4518 use."
        "assigned32" "Ranges" (rangesLiteral (assigned rows32)) ++
      definition "Unicode 4.0.0, the repertoire of ISO/IEC 10646:2003."
        "assigned40" "Ranges" (rangesLiteral (assigned rows40)) ++
      "\nend Charsets.Data\n"
    let stringprep :=
      header "Tables of RFC 3454 and RFC 4518"
        ("The tables of RFC 3454 that RFC 4518 uses (A.1, B.2, C.3, C.4, C.5, C.8) and\n" ++
         "the combining marks of RFC 4518 Appendix A, copied from the RFC text.\n" ++
         "Ranges are closed and in the order the RFC lists them. Table B.2 is grouped\n" ++
         "by code point divided by 256.")
        [r3454, r4518] ++
      "\nnamespace Charsets.Data\n" ++
      definition "RFC 3454 Table A.1: unassigned code points in Unicode 3.2."
        "tableA1" "Ranges" (rangesLiteral (rfcRanges a1)) ++
      pagedParts "RFC 3454 Table B.2: mapping for case-folding used with NFKC."
        "tableB2" "List Nat" hexList (rfcMappings b2) ++
      definition "RFC 3454 Table C.3: private use."
        "tableC3" "Ranges" (rangesLiteral (rfcRanges c3)) ++
      definition "RFC 3454 Table C.4: non-character code points."
        "tableC4" "Ranges" (rangesLiteral (rfcRanges c4)) ++
      definition "RFC 3454 Table C.5: surrogate codes."
        "tableC5" "Ranges" (rangesLiteral (rfcRanges c5)) ++
      definition "RFC 3454 Table C.8: change display properties or are deprecated."
        "tableC8" "Ranges" (rangesLiteral (rfcRanges c8)) ++
      definition "RFC 4518 Appendix A: combining marks."
        "combiningMarks" "Ranges" (rangesLiteral marks) ++
      "\nend Charsets.Data\n"
    let listed := exclusions ce32
    let classOf := fun (c : Nat) =>
      ((rows32.toList.find? fun r => r.lo ≤ c && c ≤ r.hi).map (·.combiningClass)).getD 0
    let pairs := decomp.filterMap fun (p, compat, mapping) =>
      match compat, mapping with
      | false, [a, b] =>
        if listed.contains p || classOf a != 0 then none else some (a, b, p)
      | _, _ => none
    let sorted := (pairs.toArray.qsort fun x y => x.1 < y.1 || (x.1 == y.1 && x.2.1 < y.2.1)).toList
    let grouped := (sorted.foldl (fun (acc : List (Nat × List (Nat × Nat))) (a, b, p) =>
      match acc with
      | (a', ps) :: rest => if a' == a then (a', (b, p) :: ps) :: rest else (a, [(b, p)]) :: acc
      | [] => [(a, [(b, p)])]) []).map (fun (a, ps) => (a, ps.reverse)) |>.reverse
    let normalization :=
      header "Normalization data of Unicode 3.2.0"
        ("The fields of the Unicode Character Database 3.2.0 that Unicode Standard\n" ++
         "Annex #15 uses: canonical combining classes, decomposition mappings and the\n" ++
         "composition exclusions. `compositionPairs` lists, by first character, the\n" ++
         "pairs with a primary composite; `Charsets.Normalize` proves it agrees with\n" ++
         "the other three tables. Tables keyed by code point are grouped by code\n" ++
         "point divided by 256.")
        [ud32, ce32] ++
      "\nnamespace Charsets.Data\n" ++
      definition "Nonzero canonical combining classes (field 3 of `UnicodeData.txt`)."
        "combiningClasses" "Paged Nat"
        (pagedLiteral (fun (c : Nat) => toString c) (combiningClasses rows32)) ++
      pagedParts ("Decomposition mappings (field 5 of `UnicodeData.txt`), one level, as\n" ++
          "published: whether the mapping is a compatibility mapping, and the mapping.")
        "decompositions" "Bool × List Nat"
        (fun (v : Bool × List Nat) => s!"({v.1}, {hexList v.2})") decomp ++
      definition "The code points listed in `CompositionExclusions.txt`."
        "listedExclusions" "List Nat" (listLiteral "  " (listed.map hex)) ++
      definition ("For each first character, the second characters it composes with and the\n" ++
          "primary composite of each pair.")
        "compositionPairs" "Paged (List (Nat × Nat))"
        (pagedLiteral (fun (ps : List (Nat × Nat)) =>
          "[" ++ ", ".intercalate (ps.map fun (b, p) => s!"({hex b}, {hex p})") ++ "]") grouped) ++
      "\nend Charsets.Data\n"
    let tests := normalizationTests nt32
    let conformance :=
      header "Normalization conformance test of Unicode 3.2.0"
        ("Columns c1 (source) and c4 (its Normalization Form KC) of every line of the\n" ++
         "test file, in file order, in groups of 128 lines.")
        [nt32] ++
      "\nnamespace Charsets.Data\n" ++
      String.join ((chunks 128 tests).zipIdx.map fun (group, i) =>
        definition s!"Test lines, group {i}: source string and its Normalization Form KC."
          s!"normalizationTests{i}" "List (List Nat × List Nat)"
          (listLiteral "  " (group.map fun (a, b) => s!"({hexList a}, {hexList b})"))) ++
      definition "Every test line, in file order."
        "normalizationTests" "List (List (List Nat × List Nat))"
        (listLiteral "  " ((List.range (chunks 128 tests).length).map fun i =>
          s!"normalizationTests{i}")) ++
      "\nend Charsets.Data\n"
    pure [("Ucs.lean", ucs), ("Stringprep.lean", stringprep),
      ("Normalization.lean", normalization), ("NormalizationTest.lean", conformance)]
  match result with
  | .error e => IO.eprintln e; return 1
  | .ok files =>
    let data : System.FilePath := "rfc/charsets/Charsets/Data"
    IO.FS.createDirAll data
    for (name, text) in files do
      IO.FS.writeFile (data / name) text
      IO.println s!"wrote {data / name} ({text.length} characters)"
    return 0
