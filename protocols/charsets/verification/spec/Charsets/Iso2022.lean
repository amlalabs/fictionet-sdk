/-!
# ISO/IEC 2022 code extension for the ASN.1 register-defined strings

TeletexString, VideotexString, GraphicString, GeneralString and
ObjectDescriptor are defined by entries of the ISO International Register of
Coded Character Sets to be used with Escape Sequences (X.680 41, Table 8;
Table 6 of clause 37 in the 2002 edition). Their contents octets are those
"specified in ISO/IEC 2022 for encodings in an 8-bit environment, using the
escape sequence and character codings registered in accordance with ISO/IEC
2375" (X.690 8.23.5; 8.21.5 in the 2002 edition, same words). This module
states that coding once, over a register given as data:

* `Entry`, `Register`: what an entry of the register says. Its kind, its
  designating escape sequences, and which cells are characters.
* `held`: the entries this module holds, each read from its registration.
* `StringType`: what X.680 Table 8 and X.690 Table 3 say of one type.
* `read`: the characters a string of octets codes, under the basic encoding
  rules.
* `derCoding`: the one coding the distinguished encoding rules leave
  (X.690 11.4 with 7.4).
* `Ber`, `Der`: contents octets and the value they code.

ISO/IEC 2022:1994 is cited as ECMA-35 (6th edition, the same text), ISO/IEC
6429:1992 as ECMA-48 (5th edition). Clause numbers of X.680 and X.690 are
those of the 02/2021 editions; the 07/2002 editions have the same rules at
X.680 37 Table 6, X.690 8.21.5 with Table 3, and X.690 11.4.

## The register is open

ISO/IEC 2375 keeps registering entries, and GraphicString is "All G sets",
GeneralString "All G and all C sets" (X.680 Table 8). So every definition
here takes the register as a parameter. `held` has the entries that define
TeletexString, all of them, and entry 1. A spec that reads another type
takes its register as a parameter that agrees with `held`
(`Register.Extends`) and is consistent (`Register.Sound`).

VideotexString is defined by entries 1, 13, 72, 73, 87, 89, 102, 108, 126,
128, 129, 144, 150, 153, 164, 165 and 168. This module holds 1, 87, 102,
126, 144, 150, 153, 164, 165 and 168 of them. It does not hold 13, 72, 73,
89, 108, 128 and 129.

## The code structure, and what the registrations leave out

X.690 8.23.5.1: "An escape sequence shall not be used unless it is one of
those specified by one of the registration numbers used to define the
character string type". The entries of graphic and control sets specify
designating escape sequences and nothing else. So a string has:

* designations (ECMA-35 14.2, 14.3), each one a sequence its entry lists;
* the shift functions that are cells of the control sets designated at the
  time: LS0 and LS1 in a C0 set (ECMA-35 7.3 Table 2, 8.3.1), SS2 and SS3
  in a C0 or C1 set (Table 2 and NOTE 23, 8.4);
* no LS2, LS3, LS1R, LS2R or LS3R: ECMA-35 Table 2 codes them as escape
  sequences ESC Fs, which are registered as single control functions (6.5),
  not as a G or C set. So nothing is ever invoked in GR, and octets 10/0 to
  15/15 occur only after a single shift with GR as the single-shift area;
* no ESC Fe form of a C1 control function (ECMA-35 6.4.3): in an 8-bit
  code a designated C1 set is in columns 08 and 09 (8.5.2);
* no announcer (X.690 8.23.5.4: "Announcers shall not be used unless
  explicitly permitted by the user of ASN.1").

ECMA-35 8.4 leaves the single-shift area, GL or GR, to "the specification
of the version of the code", and X.690 does not choose. `read` takes the
area, and `Ber` reads either.
-/

namespace Charsets.Iso2022

/-! ## Control sequences (ECMA-48 5.4)

A control set may hold CONTROL SEQUENCE INTRODUCER (registration 107 has it
at 9/11). What follows it is a control sequence of ECMA-48. -/

/-- ECMA-48 5.4.2: semicolons separate parameter substrings, including
empty substrings that select defaults. -/
def csiFields : List Nat → List (List Nat)
  | [] => [[]]
  | p :: ps =>
    let fields := csiFields ps
    if p = 0x3B then [] :: fields else
      match fields with
      | [] => [[p]]
      | f :: fs => (p :: f) :: fs

/-- The decimal notation of ECMA-48 5.4.2 a) and the colon-separated
fraction expressly described in 5.4.2 b). Both parts contain decimal digits.
Other separator conventions are not defined by that clause and are not
modeled here. Leading zeros are permitted (5.4.2 f)). -/
def csiDecimalParts (field : List Nat) : Option (Nat × List Nat) :=
  let whole := field.takeWhile (· != 0x3A)
  if whole.isEmpty || !whole.all (fun p => 0x30 ≤ p && p ≤ 0x39) then none
  else
    let n := whole.foldl (fun n p => 10 * n + (p - 0x30)) 0
    match field.dropWhile (· != 0x3A) with
    | [] => some (n, [])
    | _ :: fraction =>
        if !fraction.isEmpty && fraction.all (fun p => 0x30 ≤ p && p ≤ 0x39)
        then some (n, fraction) else none

/-- A decimal parameter with an integer value. Fractional digits must all
be zero when selecting an integer-numbered action (ECMA-48 5.4.3). -/
def csiInteger (field : List Nat) : Option Nat := do
  let (n, fraction) ← csiDecimalParts field
  if fraction.all (· == 0x30) then some n else none

/-- The general numeric substring syntax of ECMA-48 5.4.2 b). A colon
is permitted as an internal separator, including for fractional values.
Whether an omitted value is allowed is specified by the control function. -/
def csiNumber (hasDefault : Bool) (field : List Nat) : Bool :=
  if field.isEmpty then hasDefault
  else (csiDecimalParts field).isSome

/-- A selective parameter names an assigned action in the function's
numbered list (ECMA-48 5.4.3); an empty field uses its specified default. -/
def csiSelection (default : Option Nat) (assigned : Nat → Bool)
    (field : List Nat) : Bool :=
  (if field.isEmpty then default else csiInteger field).any assigned

/-- Fixed arity, with omitted trailing fields interpreted as defaults,
as permitted by ECMA-48 5.4.2 h). Extra fields are not permitted. -/
def csiArguments : List (List Nat → Bool) → List (List Nat) → Bool
  | [], [] => true
  | [], _ :: _ => false
  | rule :: rules, [] => rule [] && csiArguments rules []
  | rule :: rules, field :: fields => rule field && csiArguments rules fields

/-- Parameter counts, defaults and assigned selective values of the
control functions in ECMA-48 8.3. Private parameter strings and private
finals retain their application-defined meaning (5.4 and 5.4.1).

DA device identifiers and FNT font identifiers depend on external registers;
this predicate checks their parameter shape, not membership in those
collections. STAB identifiers refer to application-defined tabulation tables
(8.3.144). No public IGS identifier exists: 8.3.66 requires ISO 7350
registration, and the registration authority reported that none had ever
been registered (Unicode liaison report to JTC1/SC2, July 2021, page 2).
SGR 26 and 50 are included by T.416 11.1.8 note 4; they are not reserved for
future standardization. Colon-separated numbers use the decimal fractional
convention described in 5.4.2 b); other conventions are not modeled. -/
def csiParameters (params intermediates : List Nat) (final : Nat) : Bool :=
  let fields := csiFields params
  let bounded (max : Nat) := csiSelection (some 0) (· ≤ max)
  let number := csiNumber true
  let required := csiNumber false
  let count := csiSelection (some 1) (fun _ => true)
  let requiredCount := csiSelection none (fun _ => true)
  let fixed := fun rules => csiArguments rules fields
  if (0x70 ≤ final && final ≤ 0x7E) || params.head?.any (· ≥ 0x3C) then true
  else match intermediates, final with
  -- ICH, CNL, CPL, CHA, CHT, IL, DL, DCH, SU, SD, NP, PP, ECH,
  -- CVT, CBT and REP count characters, lines, pages or tabulation stops.
  | [], 0x40 | [], 0x45 | [], 0x46 | [], 0x47 | [], 0x49 | [], 0x4C
  | [], 0x4D | [], 0x50 | [], 0x53 | [], 0x54 | [], 0x55
  | [], 0x56 | [], 0x58 | [], 0x59 | [], 0x5A | [], 0x62 => fixed [count]
  -- CUU, CUD, CUF, CUB, HPA, HPR, VPA, VPR, HPB and VPB may
  -- use size units under positioning unit mode (F.4.1).
  | [], 0x41 | [], 0x42 | [], 0x43 | [], 0x44 | [], 0x60
  | [], 0x61 | [], 0x64 | [], 0x65 | [], 0x6A
  | [], 0x6B => fixed [number]
  | [], 0x48 | [], 0x52 => fixed [count, count]         -- CUP, CPR
  | [], 0x66 => fixed [number, number]                 -- HVP, including PUM
  -- ED, EL, EF and EA; SDS.
  | [], 0x4A | [], 0x4B | [], 0x4E | [], 0x4F
  | [], 0x5D => fixed [bounded 2]
  | [], 0x51 => fixed [bounded 4]                       -- SEE
  | [], 0x57 => fields.all (bounded 6)                  -- CTC
  | [], 0x5B | [], 0x5E => fixed [bounded 1]            -- SRS, SIMD
  | [], 0x5C => fixed [bounded 5]                       -- PTX
  | [], 0x63 => fixed [csiSelection (some 0) (fun _ => true)] -- DA
  | [], 0x67 => fixed [bounded 5]                       -- TBC
  -- SM and RM: 19 and 20 shall not be used; no default parameter.
  | [], 0x68 | [], 0x6C =>
      fields.all (csiSelection none (fun n =>
        (1 ≤ n && n ≤ 18) || n == 21 || n == 22))
  | [], 0x69 => fixed [bounded 7]                       -- MC
  -- SGR: 38, 48 and 56 to 59 are reserved for future standardization.
  -- 26 and 50 refer to proportional spacing and its cancellation in T.61.
  | [], 0x6D => fields.all (csiSelection (some 0) (fun n =>
      (n ≤ 55 && n != 38 && n != 48) || (60 ≤ n && n ≤ 65)))
  | [], 0x6E => fixed [bounded 6]                       -- DSR
  | [], 0x6F => fields.all (bounded 11)                 -- DAQ
  -- SL, SR, PPA, PPR and PPB count positions or pages.
  | [0x20], 0x40 | [0x20], 0x41 | [0x20], 0x50
  | [0x20], 0x51 | [0x20], 0x52 => fixed [count]
  | [0x20], 0x5C | [0x20], 0x66 => fixed [number]       -- SACS, SRCS
  | [0x20], 0x42 => fixed [number, number]              -- GSM
  -- GSS, TSS, SLH, SLL, SSW, SCS and SLS use size units and have
  -- one numeric parameter with no default.
  | [0x20], 0x43 | [0x20], 0x45 | [0x20], 0x55
  | [0x20], 0x56 | [0x20], 0x5B
  | [0x20], 0x67 | [0x20], 0x68 => fixed [required]
  -- FNK identifies a key; TATE, TALE, TAC, TSR, SPH and SPL identify
  -- a position. None has a default parameter.
  | [0x20], 0x57
  | [0x20], 0x60 | [0x20], 0x61 | [0x20], 0x62
  | [0x20], 0x64 | [0x20], 0x69 | [0x20], 0x6A => fixed [requiredCount]
  | [0x20], 0x44 => fixed [bounded 9,
      csiSelection (some 0) (fun _ => true)]            -- FNT
  | [0x20], 0x46 => fields.all (bounded 8)              -- JFY
  | [0x20], 0x47 | [0x20], 0x54 => fixed [required, required] -- SPI, DTA
  | [0x20], 0x48 => fields.all (bounded 6)              -- QUAD
  | [0x20], 0x49 => fixed [bounded 8]                  -- SSU
  | [0x20], 0x4A => fixed [bounded 15]                 -- PFS
  | [0x20], 0x4B => fixed [bounded 6]                  -- SHS
  | [0x20], 0x4C => fixed [bounded 9]                  -- SVS
  | [0x20], 0x4D => false                             -- IGS: no registered repertoire
  | [0x20], 0x4F => fixed [csiSelection none (fun n => n == 1 || n == 2)] -- IDCS
  | [0x20], 0x53 => fixed [bounded 7, bounded 2]        -- SPD
  | [0x20], 0x58 | [0x20], 0x5A | [0x20], 0x5F => fixed [bounded 2] -- SPQR, PEC, GCC
  | [0x20], 0x59 => fixed [csiSelection (some 0) (fun _ => true),
      csiSelection (some 0) (fun _ => true)]            -- SEF
  | [0x20], 0x5D => fields.all (bounded 22)             -- SAPV
  | [0x20], 0x5E => fixed [csiSelection none (fun _ => true)] -- STAB
  -- TCC requires a position; its target character defaults to SPACE.
  | [0x20], 0x63 => fixed [requiredCount, csiSelection (some 32) (fun n =>
      (32 ≤ n && n ≤ 127) || (160 ≤ n && n ≤ 255))]
  | [0x20], 0x65 => fixed [bounded 7]                  -- SCO
  | [0x20], 0x6B => fixed [csiSelection none (fun n => n == 1 || n == 2),
      csiSelection none (· ≤ 2)]                       -- SCP
  | _, _ => false

/-- ECMA-48 5.4 and Tables 3 and 4: a control sequence uses an allocated
intermediate/final combination, or a final from 07/00 to 07/14 reserved for
private use. Section 5.4.1 permits private parameter strings only when the
first parameter byte is 03/12 to 03/15; otherwise 5.4.2 permits only digits,
the fractional separator and the parameter separator. Section 9 also permits
the corresponding bytes in columns 10 to 15 in an eight-bit environment;
their high bits do not change the control syntax. The raw characters remain
part of the string value. The individual definitions of SPH and SPL in
8.3.131 and 8.3.133 allocate SPACE 06/09 and SPACE 06/10, despite their
omission from the summary in Table 4. -/
def csiSyntax (params intermediates : List Nat) (final : Nat) : Bool :=
  params.all (fun p => p < 0x100 && 0x30 ≤ p % 0x80 && p % 0x80 ≤ 0x3F) &&
  intermediates.all (fun i => i < 0x100 && 0x20 ≤ i % 0x80 && i % 0x80 ≤ 0x2F) &&
  (match params with
   | [] => true
   | p :: _ => p % 0x80 ≥ 0x3C || params.all (fun q => q % 0x80 ≤ 0x3B)) &&
  final < 0x100 &&
  (let f := final % 0x80
   (0x70 ≤ f && f ≤ 0x7E) ||
   (intermediates == [] && 0x40 ≤ f && f ≤ 0x6F && f != 0x5F) ||
   (intermediates.map (· % 0x80) == [0x20] &&
     (0x40 ≤ f && f ≤ 0x6B && f != 0x4E))) &&
  csiParameters (params.map (· % 0x80)) (intermediates.map (· % 0x80)) (final % 0x80)

/-- Teletex control-sequence coding (T.61 4.2.3.1 c)): parameter,
intermediate and final bytes use columns 3, 2 and 4 to 7 respectively.
Its note forbids leading zeros in numeric parameter representations;
a single zero before a fractional separator is not a leading zero.
Optional control functions and parameter values retain their ISO definitions
(T.61 E.3.2). Private parameter strings have no standardized numeric meaning
(ISO/IEC 6429 5.4.1 b)). The wider high-bit aliases of ISO/IEC 6429 clause 9
remain available to UCS strings through `csiSyntax`. -/
def teletexCsiSyntax (params intermediates : List Nat) (final : Nat) : Bool :=
  csiSyntax params intermediates final &&
  params.all (· < 0x80) && intermediates.all (· < 0x80) && final < 0x80 &&
  (params.head?.any (· ≥ 0x3C) ||
    (csiFields params).all (fun field => match field with
      | 0x30 :: d :: _ => !(0x30 ≤ d && d ≤ 0x39)
      | _ => true))

/-! ## The register -/

/-- The kinds of coded character set (ECMA-35 6.3.1, 6.4.1): a set of 94
graphic characters, of 96, of 94×94 in two bytes, a primary set of control
functions (C0), or a supplementary one (C1). Multiple-byte sets of three or
more bytes and multiple-byte 96-sets (ECMA-35 14.3.2 Table 6) have no kind
here: no entry that this module holds is one. -/
inductive Kind where
  | g94
  | g96
  | g94x94
  | c0
  | c1
  deriving DecidableEq, Repr

def Kind.isGraphic : Kind → Bool
  | .g94 | .g96 | .g94x94 => true
  | .c0 | .c1 => false

/-- What a cell of a control set is to the code structure. -/
inductive ControlFn where
  /-- A control function that is a character of the string. -/
  | character
  /-- A locking shift that invokes G`element` in GL: LS0 and LS1 (ECMA-35
  8.3.1). -/
  | lockingShift (element : Nat)
  /-- A single shift that takes one character from G`element`: SS2 and SS3
  (ECMA-35 8.4). -/
  | singleShift (element : Nat)
  /-- CONTROL SEQUENCE INTRODUCER (ECMA-48 5.4, 8.3.16). -/
  | csi
  deriving DecidableEq, Repr

/-- One entry of the register (ISO/IEC 2375:2003 Annex A.1: its cover page
gives the type of the set and its escape sequences, its code table the
characters). -/
structure Entry where
  kind : Kind
  /-- The designating escape sequences the entry lists: the octets after
  ESC, and the code element. The element is 0 to 3 for G0 to G3; for a
  control set it is 0 for C0 and 1 for C1, as its kind says (ECMA-35 6.4.1:
  a primary set is never C1, a supplementary set never C0). -/
  designations : List (List Nat × Nat)
  /-- A graphic set: the cells that are characters, each cell as its octets
  in GL, one for a 94 or 96 set, two for a 94×94 set. -/
  assigned : List Nat → Bool := fun _ => false
  /-- A control set: what the octet is, in columns 00 and 01 for a C0 set
  and 08 and 09 for a C1 set. ESCAPE is not listed: it is at 1/11 in every
  primary set (ECMA-35 6.2.2, 6.4.2), and `read` takes it from there. -/
  control : Nat → Option ControlFn := fun _ => none

/-- A register: entries by registration number. -/
abbrev Register := List (Nat × Entry)

/-- The entry with registration number `n`. -/
def Register.entry? (reg : Register) (n : Nat) : Option Entry :=
  (reg.find? (·.1 == n)).map (·.2)

/-- One designating escape sequence of a register: the octets after ESC, the
code element, and the number and kind of the entry that lists it. -/
structure Designation where
  octets : List Nat
  element : Nat
  entry : Nat
  kind : Kind
  deriving DecidableEq, Repr

/-- Every designating escape sequence of the register. -/
def Register.designations (reg : Register) : List Designation :=
  reg.flatMap fun ne => ne.2.designations.map fun si => ⟨si.1, si.2, ne.1, ne.2.kind⟩

/-! ## The entries held

Each entry is read from its registration: the sequences from its first page,
the cells from its code table. -/

/-- `n` lies in the closed range from `a` to `b`. -/
def inRange (a b n : Nat) : Bool := a ≤ n && n ≤ b

/-- The cells of a 94×94 set, by rows: first row, last row, and the ranges of
cell numbers (1 to 94) that are characters in each of those rows. -/
abbrev RowTable := List (Nat × Nat × List (Nat × Nat))

def RowTable.has (t : RowTable) (row cell : Nat) : Bool :=
  t.any (fun (r1, r2, cs) => inRange r1 r2 row && cs.any (fun (a, b) => inRange a b cell))

/-- ISO-IR 168 (JIS X 0208-1990), 6879 characters. -/
def jis168Rows : RowTable :=
  [ (1, 1, [(1, 94)]),
    (2, 2, [(1, 14), (26, 33), (42, 48), (60, 74), (82, 89), (94, 94)]),
    (3, 3, [(16, 25), (33, 58), (65, 90)]),
    (4, 4, [(1, 83)]),
    (5, 5, [(1, 86)]),
    (6, 6, [(1, 24), (33, 56)]),
    (7, 7, [(1, 33), (49, 81)]),
    (8, 8, [(1, 32)]),
    (16, 46, [(1, 94)]),
    (47, 47, [(1, 51)]),
    (48, 83, [(1, 94)]),
    (84, 84, [(1, 6)]) ]

/-- ISO-IR 87 (JIS C 6226-1983), 6877 characters: ISO-IR 168 without 84/05
and 84/06, which 168 adds (its description). -/
def jis87Rows : RowTable :=
  [ (1, 1, [(1, 94)]),
    (2, 2, [(1, 14), (26, 33), (42, 48), (60, 74), (82, 89), (94, 94)]),
    (3, 3, [(16, 25), (33, 58), (65, 90)]),
    (4, 4, [(1, 83)]),
    (5, 5, [(1, 86)]),
    (6, 6, [(1, 24), (33, 56)]),
    (7, 7, [(1, 33), (49, 81)]),
    (8, 8, [(1, 32)]),
    (16, 46, [(1, 94)]),
    (47, 47, [(1, 51)]),
    (48, 83, [(1, 94)]),
    (84, 84, [(1, 4)]) ]

/-- ISO-IR 165 (GB 2312 with GB 6345.1 and GB 8565.2): the 8444 cells in
ITU-T T.52 8.3, with the total specified in 7.2.2. Row 11 cells 33 to 94
are empty in that complete chart. Row 6 adds Greek final sigma at 6/57 and 22 background
characters at 6/60 to 6/81; row 8 has the six special syllable characters
8/27 to 8/32; rows 10 and 11 are the half-width characters; rows 12 to 15
and 90 to 94 are the added Chinese characters (row 14 ends at 92); rows 88
and 89 are empty (its 1.12). -/
def ir165Rows : RowTable :=
  [ (1, 1, [(1, 94)]),
    (2, 2, [(17, 66), (69, 78), (81, 92)]),
    (3, 3, [(1, 94)]),
    (4, 4, [(1, 83)]),
    (5, 5, [(1, 86)]),
    (6, 6, [(1, 24), (33, 57), (60, 81)]),
    (7, 7, [(1, 33), (49, 81)]),
    (8, 8, [(1, 32), (37, 73)]),
    (9, 9, [(4, 79)]),
    (10, 10, [(1, 94)]),
    (11, 11, [(1, 32)]),
    (12, 13, [(1, 94)]),
    (14, 14, [(1, 92)]),
    (15, 54, [(1, 94)]),
    (55, 55, [(1, 89)]),
    (56, 87, [(1, 94)]),
    (90, 94, [(1, 94)]) ]

/-- A 94×94 cell: two octet values 0x21 to 0x7E, row and cell 1 to 94. -/
def cell94x94 (t : RowTable) (r c : Nat) : Bool :=
  inRange 0x21 0x7E r && inRange 0x21 0x7E c && t.has (r - 0x20) (c - 0x20)

/-- The cells that are characters, from each ISO-IR entry's code table:
cells marked "This position shall not be used" (crossed in the table) are
not characters. Cells are column/row values; a 94 set uses 2/1 to 7/14, a 96
set 2/0 to 7/15. -/
def cellAssigned : Nat → List Nat → Bool
  -- ISO-IR 6 (ASCII graphics): all 94.
  | 6, [p] => inRange 0x21 0x7E p
  -- ISO-IR 102 (T.61 primary set), 88: not 5/12, 5/14, 6/0, 7/11, 7/13, 7/14.
  | 102, [p] => inRange 0x21 0x7E p && !([0x5C, 0x5E, 0x60, 0x7B, 0x7D, 0x7E].contains p)
  -- ISO-IR 103 (T.61 supplementary set), 67: not 2/9, 2/10, 2/12 to 2/15,
  -- 3/9, 3/10, 4/0, 4/9, column 5, 6/5.
  | 103, [p] =>
    inRange 0x21 0x7E p && !inRange 0x50 0x5F p &&
      !([0x29, 0x2A, 0x2C, 0x2D, 0x2E, 0x2F, 0x39, 0x3A, 0x40, 0x49, 0x65].contains p)
  -- ISO-IR 150 (Greek primary set): not 5/2, 5/10, 6/0, 7/10.
  | 150, [p] => inRange 0x21 0x7E p && !([0x52, 0x5A, 0x60, 0x7A].contains p)
  -- ISO-IR 126 (Latin/Greek right-hand part), 90: not 2/4, 2/5, 2/10, 2/14,
  -- 5/2, 7/15.
  | 126, [p] => inRange 0x20 0x7F p && !([0x24, 0x25, 0x2A, 0x2E, 0x52, 0x7F].contains p)
  -- ISO-IR 144 (Latin/Cyrillic right-hand part): every cell of its table and
  -- listing names a character.
  | 144, [p] => inRange 0x20 0x7F p
  -- ISO-IR 153 (basic Cyrillic), 68: 2/0, 2/1, 2/13, columns 3 to 6, 7/1.
  | 153, [p] => p == 0x20 || p == 0x21 || p == 0x2D || inRange 0x30 0x6F p || p == 0x71
  -- ISO-IR 156 (ISO/IEC 6937 supplementary set): not 2/4, 2/6, 4/0, 4/9,
  -- 4/12, 5/8 to 5/11, 6/5 (its listing; the entry's description says 87
  -- characters, while its table and listing name 86).
  | 156, [p] =>
    inRange 0x20 0x7F p && !inRange 0x58 0x5B p &&
      !([0x24, 0x26, 0x40, 0x49, 0x4C, 0x65].contains p)
  -- ISO-IR 164 (Hebrew supplementary set), 27: 6/0 to 7/10.
  | 164, [p] => inRange 0x60 0x7A p
  | 87, [r, c] => cell94x94 jis87Rows r c
  | 165, [r, c] => cell94x94 ir165Rows r c
  | 168, [r, c] => cell94x94 jis168Rows r c
  | _, _ => false

/-- ISO-IR 1 (the control characters of ISO 646): all 32 cells. 0/14 and
0/15, SHIFT-OUT and SHIFT-IN there, are LS1 and LS0 in an 8-bit code
(ECMA-35 7.3 Table 2). -/
def ir1Control (b : Nat) : Option ControlFn :=
  if b == 0x0E then some (.lockingShift 1)
  else if b == 0x0F then some (.lockingShift 0)
  else if b < 0x20 && b != 0x1B then some .character
  else none

/-- ISO-IR 106 (T.61 primary set of control functions), ten cells: BS 0/8,
LF 0/10, FF 0/12, CR 0/13, LS1 0/14, LS0 0/15, SS2 1/9, SUB 1/10, ESC 1/11,
SS3 1/13. -/
def ir106Control (b : Nat) : Option ControlFn :=
  if [0x08, 0x0A, 0x0C, 0x0D, 0x1A].contains b then some .character
  else if b == 0x0E then some (.lockingShift 1)
  else if b == 0x0F then some (.lockingShift 0)
  else if b == 0x19 then some (.singleShift 2)
  else if b == 0x1D then some (.singleShift 3)
  else none

/-- ISO-IR 107 (T.61 supplementary set of control functions), three cells:
PLD 8/11, PLU 8/12, CSI 9/11. -/
def ir107Control (b : Nat) : Option ControlFn :=
  if b == 0x8B || b == 0x8C then some .character
  else if b == 0x9B then some .csi
  else none

/-- The entries this module holds, with the kind of each (the TYPE of the
ISO-IR entry) and its designating escape sequences exactly as the entry
lists them. They are entry 1 and the entries that define TeletexString
(X.680 Table 8): 6, 87, 102, 103, 106, 107, 126, 144, 150, 153, 156, 164,
165, 168. -/
def held : Register :=
  [ (1, { kind := .c0, designations := [([0x21, 0x40], 0)], control := ir1Control }),
    (6, { kind := .g94, assigned := cellAssigned 6,
          designations := [([0x28, 0x42], 0), ([0x29, 0x42], 1)] }),
    (87, { kind := .g94x94, assigned := cellAssigned 87,
           designations := [([0x24, 0x42], 0), ([0x24, 0x29, 0x42], 1),
             ([0x24, 0x2A, 0x42], 2), ([0x24, 0x2B, 0x42], 3)] }),
    (102, { kind := .g94, assigned := cellAssigned 102,
            designations := [([0x28, 0x75], 0), ([0x29, 0x75], 1),
              ([0x2A, 0x75], 2), ([0x2B, 0x75], 3)] }),
    (103, { kind := .g94, assigned := cellAssigned 103,
            designations := [([0x28, 0x76], 0), ([0x29, 0x76], 1),
              ([0x2A, 0x76], 2), ([0x2B, 0x76], 3)] }),
    (106, { kind := .c0, designations := [([0x21, 0x45], 0)], control := ir106Control }),
    (107, { kind := .c1, designations := [([0x22, 0x48], 1)], control := ir107Control }),
    (126, { kind := .g96, assigned := cellAssigned 126,
            designations := [([0x2D, 0x46], 1), ([0x2E, 0x46], 2), ([0x2F, 0x46], 3)] }),
    (144, { kind := .g96, assigned := cellAssigned 144,
            designations := [([0x2D, 0x4C], 1), ([0x2E, 0x4C], 2), ([0x2F, 0x4C], 3)] }),
    (150, { kind := .g94, assigned := cellAssigned 150,
            designations := [([0x28, 0x21, 0x40], 0), ([0x29, 0x21, 0x40], 1),
              ([0x2A, 0x21, 0x40], 2), ([0x2B, 0x21, 0x40], 3)] }),
    (153, { kind := .g96, assigned := cellAssigned 153,
            designations := [([0x2D, 0x4F], 1), ([0x2E, 0x4F], 2), ([0x2F, 0x4F], 3)] }),
    (156, { kind := .g96, assigned := cellAssigned 156,
            designations := [([0x2D, 0x52], 1), ([0x2E, 0x52], 2), ([0x2F, 0x52], 3)] }),
    (164, { kind := .g96, assigned := cellAssigned 164,
            designations := [([0x2D, 0x53], 1), ([0x2E, 0x53], 2), ([0x2F, 0x53], 3)] }),
    (165, { kind := .g94x94, assigned := cellAssigned 165,
            designations := [([0x24, 0x28, 0x45], 0), ([0x24, 0x29, 0x45], 1),
              ([0x24, 0x2A, 0x45], 2), ([0x24, 0x2B, 0x45], 3)] }),
    (168, { kind := .g94x94, assigned := cellAssigned 168,
            designations := [([0x26, 0x40, 0x1B, 0x24, 0x42], 0),
              ([0x26, 0x40, 0x1B, 0x24, 0x29, 0x42], 1),
              ([0x26, 0x40, 0x1B, 0x24, 0x2A, 0x42], 2),
              ([0x26, 0x40, 0x1B, 0x24, 0x2B, 0x42], 3)] }) ]

/-- A register agrees with the entries this module holds. -/
def Register.Extends (reg : Register) : Prop :=
  ∀ n e, held.entry? n = some e → reg.entry? n = some e

/-! ## The string types -/

/-- What X.680 Table 8 and X.690 Table 3 say of one string type. -/
structure StringType where
  /-- X.680 Table 8: the entries that define the type, by number and kind. -/
  defines : Nat → Kind → Bool
  /-- X.690 Table 3, "Assumed G0". -/
  g0 : Nat
  /-- X.690 Table 3, "Assumed C0 & C1". -/
  c0 : Option Nat
  c1 : Option Nat
  /-- X.680 Table 8: every type here has "+ SPACE"; this says whether it
  also has "+ DELETE". -/
  delete : Bool
  /-- The control sequences allowed after CSI: parameter bytes, intermediate
  bytes and final byte. -/
  csi : List Nat → List Nat → Nat → Bool

/-- TeletexString (T61String). X.680 Table 8: "6, 87, 102, 103, 106, 107,
126, 144, 150, 153, 156, 164, 165, 168 + SPACE + DELETE". X.690 Table 3:
102 as G0, 106 as C0, 107 as C1. Control sequences are coded as T.61
4.2.3.1 c) says. -/
def teletex : StringType where
  defines n _ := [6, 87, 102, 103, 106, 107, 126, 144, 150, 153, 156, 164, 165, 168].contains n
  g0 := 102
  c0 := some 106
  c1 := some 107
  delete := true
  csi := teletexCsiSyntax

/-- VideotexString. X.680 Table 8: "1, 13, 72, 73, 87, 89, 102, 108, 126,
128, 129, 144, 150, 153, 164, 165, 168 + SPACE + DELETE". X.690 Table 3:
102 as G0, 1 as C0, 73 as C1. -/
def videotex : StringType where
  defines n _ :=
    [1, 13, 72, 73, 87, 89, 102, 108, 126, 128, 129, 144, 150, 153, 164, 165, 168].contains n
  g0 := 102
  c0 := some 1
  c1 := some 73
  delete := true
  csi := csiSyntax

/-- GraphicString, and ObjectDescriptor, which is "[UNIVERSAL 7] IMPLICIT
GraphicString" (X.680 48.3; 44.3 in the 2002 edition). X.680 Table 8: "All G
sets + SPACE". X.690 Table 3: 6 as G0, no C0 or C1. -/
def graphic : StringType where
  defines _ k := k.isGraphic
  g0 := 6
  c0 := none
  c1 := none
  delete := false
  csi := csiSyntax

/-- GeneralString. X.680 Table 8: "All G and all C sets + SPACE + DELETE".
X.690 Table 3: 6 as G0, 1 as C0. -/
def general : StringType where
  defines _ _ := true
  g0 := 6
  c0 := some 1
  c1 := none
  delete := true
  csi := csiSyntax

/-! ## Values -/

/-- One element of a string value. Each character belongs to one entry of
the register (X.690 11.4 NOTE 2: "Each character in a character string value
is associated with a particular entry in the International Register of Coded
Character Sets"). Combining graphic characters remain separate characters
(ECMA-35 6.3.3), also for SIZE (X.680 51.5.4). The code extension functions
(designations and shifts) select tables and are not characters. -/
inductive Elem where
  /-- SPACE, 2/0 while a 94 or 94×94 set is in GL (X.680 Table 8 "+ SPACE";
  ECMA-35 8.3.1). -/
  | space
  /-- DELETE, 7/15 while a 94 or 94×94 set is in GL (X.680 Table 8
  "+ DELETE"; ECMA-35 8.3.1). -/
  | delete
  /-- A graphic character: the registration of its set and its cell, as one
  column/row value 0x20 to 0x7F per byte (one for a 94 or 96 set, two for a
  94×94 set: row then cell, each 0x21 to 0x7E). -/
  | graphic (reg : Nat) (cell : List Nat)
  /-- A control function that is a cell of a control set: the registration
  and the octet (0x00 to 0x1F in a C0 set, 0x80 to 0x9F in a C1 set). -/
  | control (reg : Nat) (cell : Nat)
  /-- A control sequence: the registration of the control set whose CSI
  introduces it, then parameter bytes, intermediate bytes and the final
  byte (ECMA-48 5.4). -/
  | controlSequence (reg : Nat) (params : List Nat) (intermediates : List Nat) (final : Nat)
  deriving DecidableEq, Repr

def Elem.isControl : Elem → Bool
  | .control _ _ => true
  | .controlSequence _ _ _ _ => true
  | _ => false

/-! ## Reading (X.690 8.23.5)

* 8.23.5.2: "At the start of each string, certain registration numbers shall
  be assumed to be designated as G0 and/or C0 and/or C1, and invoked". Table
  3 gives them (`StringType.initial`). G1, G2 and G3 start undesignated.
* 8.23.5.3: "any escape sequence allowed by 8.23.5.1 can appear at any time,
  including at the start of the encoding".
* ECMA-35 8.3.1: LS0 and LS1 invoke G0 or G1 in GL. 8.4: SS2 and SS3 take
  one character from G2 or G3. 8.5.1: C0 is in columns 00 and 01. 8.5.2: C1
  is in columns 08 and 09. 7.3: "The designation of a control character set
  as a C0 or C1 code element shall invoke that set." -/

/-- The single-shift area (ECMA-35 8.4). -/
inductive SsArea where
  | gl
  | gr
  deriving DecidableEq, Repr

/-- The cell an octet in the single-shift area denotes for a set of kind
`k` (ECMA-35 8.4: 2/1 to 7/14 or 10/1 to 15/14 for 94 and 94×94 sets, 2/0
to 7/15 or 10/0 to 15/15 for 96 sets). -/
def ssCell (area : SsArea) (k : Kind) (b : Nat) : Option Nat :=
  let lo := if k == .g96 then 0x20 else 0x21
  let hi := if k == .g96 then 0x7F else 0x7E
  match area with
  | .gl => if inRange lo hi b then some b else none
  | .gr => if inRange (lo + 0x80) (hi + 0x80) b then some (b - 0x80) else none

/-- The code state while reading: the registrations designated as G0 to G3,
as C0 and as C1, and the element invoked in GL. -/
structure State where
  g : Nat → Option Nat
  c0 : Option Nat
  c1 : Option Nat
  gl : Nat

/-- X.690 8.23.5.2, Table 3: the assumed G0, invoked in GL, and the assumed
C0 and C1. -/
def StringType.initial (T : StringType) : State :=
  ⟨fun i => if i == 0 then some T.g0 else none, T.c0, T.c1, 0⟩

/-- Entry `r` of kind `k` designated as element `i` (ECMA-35 14.2, 14.3: it
supersedes the set that was there). -/
def State.designate (st : State) (k : Kind) (i r : Nat) : State :=
  match k with
  | .c0 => { st with c0 := some r }
  | .c1 => { st with c1 := some r }
  | _ => { st with g := fun j => if j == i then some r else st.g j }

/-- The graphic set designated as element `i`: its registration and entry. -/
def State.set? (reg : Register) (st : State) (i : Nat) : Option (Nat × Entry) :=
  match st.g i with
  | some r =>
    match reg.entry? r with
    | some e => if e.kind.isGraphic then some (r, e) else none
    | none => none
  | none => none

/-- What octet `b` is in the control sets designated: a cell of C0 in
columns 00 and 01, of C1 in columns 08 and 09, with the registration it
belongs to. ESCAPE, 1/11, is not asked of the entry. -/
def State.function (reg : Register) (st : State) (b : Nat) : Option (Nat × ControlFn) :=
  let cell (c : Option Nat) : Option (Nat × ControlFn) :=
    match c with
    | some r =>
      match reg.entry? r with
      | some e => (e.control b).map fun f => (r, f)
      | none => none
    | none => none
  if b == 0x1B then none
  else if b < 0x20 then cell st.c0
  else if inRange 0x80 0x9F b then cell st.c1
  else none

/-- X.690 8.23.5.1: the designation that starts the octets after ESC, one of
those the entries that define the type list. -/
def Register.designation? (reg : Register) (T : StringType) (rest : List Nat) :
    Option Designation :=
  reg.designations.find? fun d => T.defines d.entry d.kind && d.octets.isPrefixOf rest

/-- One character at octet `b` in GL, from the set `e` of registration `r`
invoked there, and the octets after it. With a 94 or 94×94 set, 2/0 is
SPACE and 7/15 is DELETE (ECMA-35 8.3.1); a 94×94 character takes two
octets. -/
def glElem (T : StringType) (r : Nat) (e : Entry) (b : Nat) (rest : List Nat) :
    Option (Elem × List Nat) :=
  if e.kind != .g96 && b == 0x20 then some (.space, rest)
  else if e.kind != .g96 && b == 0x7F then
    if T.delete then some (.delete, rest) else none
  else if e.kind != .g94x94 then
    if e.assigned [b] then some (.graphic r [b], rest) else none
  else
    match rest with
    | b2 :: r2 => if e.assigned [b, b2] then some (.graphic r [b, b2], r2) else none
    | [] => none

/-- The one character after a single shift, from the set `e` of
registration `r`, read in the single-shift area (ECMA-35 8.4). -/
def ssElem (area : SsArea) (r : Nat) (e : Entry) (rest : List Nat) : Option (Elem × List Nat) :=
  let n := if e.kind == .g94x94 then 2 else 1
  let cells := (rest.take n).filterMap (ssCell area e.kind)
  if cells.length == n && e.assigned cells then some (.graphic r cells, rest.drop n) else none

/-- The control sequence after CSI of registration `r` (ECMA-48 5.4):
parameter bytes 3/0 to 3/15, intermediate bytes 2/0 to 2/15, final byte 4/0
to 7/14, as the type allows. -/
def csiElem (T : StringType) (r : Nat) (rest : List Nat) : Option (Elem × List Nat) :=
  let ps := rest.takeWhile (inRange 0x30 0x3F)
  let r1 := rest.drop ps.length
  let is := r1.takeWhile (inRange 0x20 0x2F)
  match r1.drop is.length with
  | f :: r2 =>
    if inRange 0x40 0x7E f && T.csi ps is f then some (.controlSequence r ps is f, r2) else none
  | [] => none

/-- Read the octets of a string into its characters, or `none` when they
are not a valid coding. `fuel` bounds the steps; every step reads at least
one octet, so the number of octets plus one is always enough.
* ESC starts one of the designations the type's entries specify.
* CL and CR: the cell of the C0 or C1 set designated. A control character
  is a character of the string; LS0 and LS1 change what is in GL; SS2 and
  SS3 take one character from G2 or G3; CSI starts a control sequence. An
  octet that is no cell of the set designated is not a valid coding.
* GL: the set invoked there.
* GR: only after SS2 or SS3 when GR is the single-shift area. -/
def read (reg : Register) (T : StringType) (area : SsArea) :
    Nat → State → List Nat → Option (List Elem)
  | _, _, [] => some []
  | 0, _, _ :: _ => none
  | fuel + 1, st, b :: rest =>
    if b == 0x1B then
      match reg.designation? T rest with
      | some d =>
        read reg T area fuel (st.designate d.kind d.element d.entry) (rest.drop d.octets.length)
      | none => none
    else
      match st.function reg b with
      | some (r, .character) => (read reg T area fuel st rest).map (.control r b :: ·)
      | some (_, .lockingShift i) => read reg T area fuel { st with gl := i } rest
      | some (_, .singleShift i) =>
        match st.set? reg i with
        | some (r, e) =>
          match ssElem area r e rest with
          | some (x, rest') => (read reg T area fuel st rest').map (x :: ·)
          | none => none
        | none => none
      | some (r, .csi) =>
        match csiElem T r rest with
        | some (x, rest') => (read reg T area fuel st rest').map (x :: ·)
        | none => none
      | none =>
        if inRange 0x20 0x7F b then
          match st.set? reg st.gl with
          | some (r, e) =>
            match glElem T r e b rest with
            | some (x, rest') => (read reg T area fuel st rest').map (x :: ·)
            | none => none
          | none => none
        else none

/-- The characters the contents octets `c` code, read from the initial
state of the type. -/
def StringType.reads (T : StringType) (reg : Register) (area : SsArea) (c : List Nat) :
    Option (List Elem) :=
  read reg T area (c.length + 1) T.initial c

/-! ## Combining characters (ISO-IR 103, ISO-IR 156)

A registration "identifies the documents (for example, standards) which
specify" the rules by which its set is used (ISO/IEC 2375:2003 1.6): T.61
for ISO-IR 103, ISO/IEC 6937 for ISO-IR 156. The rules go with the entry,
so they hold in every string type that uses it. -/

/-- The combinations of diacritical marks (ISO-IR 103 cells) and basic Latin
letters that T.61 defines (Annex B, Figure B-1): each mark with the letters
it takes in both cases, and the letters it takes in one case only (small g
with acute, capital I with dot above, capital G with cedilla). -/
def combinations : List (Nat × String × List Nat) :=
  [ (0x41, "aeiou", []),              -- grave accent
    (0x42, "aceilnorsuyz", [0x67]),   -- acute accent
    (0x43, "aceghijosuwy", []),       -- circumflex accent
    (0x44, "ainou", []),              -- tilde
    (0x45, "aeiou", []),              -- macron
    (0x46, "agu", []),                -- breve
    (0x47, "cegz", [0x49]),           -- dot above
    (0x48, "aeiouy", []),             -- diaeresis or umlaut mark
    (0x4A, "au", []),                 -- ring
    (0x4B, "cklnrst", [0x47]),        -- cedilla
    (0x4D, "ou", []),                 -- double acute accent
    (0x4E, "aeiu", []),               -- ogonek
    (0x4F, "cdelnrstz", []) ]         -- caron

/-- Diacritical mark `d` combines with the letter at cell `l`. The pairs in
T.61 Annex B also give the coded pairs of ISO/IEC 6937:1994 Table 4. In the
latter, small g with cedilla retains its acute-mark coding (8.3 Note 11). -/
def pairCombines (d l : Nat) : Bool :=
  combinations.any (fun (d', both, single) =>
    d' == d &&
      (let small := both.toList.map Char.toNat
       small.contains l || (inRange 0x41 0x5A l && small.contains (l + 0x20)) || single.contains l))

/-- The ISO-IR 103 cells that are non-spacing diacritical marks (its note 3:
4/1 to 4/8, 4/10, 4/11, 4/13 to 4/15). ISO-IR 156 has the same mark cells
(ISO/IEC 6937:1994 Tables 3 and 4). -/
def diacritic (p : Nat) : Bool :=
  inRange 0x41 0x48 p || p == 0x4A || p == 0x4B || inRange 0x4D 0x4F p

/-- ISO-IR 103 notes 3 and 4, with T.61 4.1.3.1:
* a diacritical mark is used only with SPACE (b) and d)) or with a basic
  Latin letter it combines with (Annex B), which comes next; the letter is a
  primary set character, so of registration 102 or, by X.680 Table 8 Note 2,
  of registration 6;
* the non-spacing underline 4/12 is never used alone: a graphic character
  or SPACE follows it, possibly after control functions (e)).
ISO-IR 156 identifies ISO/IEC 6937 as its rules of use (ISO/IEC 2375:2003
1.6). ISO/IEC 6937:1994 8.1, 8.3 and Table 4 require the same letter pairs,
with a primary-set letter (registration 6, by 10.3). Its 8.3(b) permits only
the other ten marks with SPACE: grave, circumflex and tilde use their
single primary-set characters instead.
Code extension functions (designations and shifts) are not characters and
may come between. -/
def combining : List Elem → Bool
  | [] => true
  | .graphic r [p] :: rest =>
    (if r == 103 then
      (!diacritic p || rest.head? == some .space ||
        rest.head?.any fun x =>
          match x with
          | .graphic r' [l] => (r' == 6 || r' == 102) && pairCombines p l
          | _ => false) &&
      (p != 0x4C ||
        (let after := rest.dropWhile Elem.isControl
         after.head? == some .space ||
           after.head?.any fun x =>
             match x with
             | .graphic _ _ => true
             | _ => false))
    else if r == 156 then
      !diacritic p ||
        (p != 0x41 && p != 0x43 && p != 0x44 && rest.head? == some .space) ||
        rest.head?.any fun x =>
          match x with
          | .graphic 6 [l] => pairCombines p l
          | _ => false
    else true) && combining rest
  | _ :: rest => combining rest

/-! ## The DER coding (X.690 11.4, 7.4)

X.690 11.4: "The encoding of values of the GeneralString type (and all other
restricted character string types defined by reference to the International
Register of Coded Character Sets) shall generate escape sequences to
designate and invoke a new register entry only when the register entry for
the character is not currently designated as the G0, G1, G2, G3, C0, or C1
set. All designations and invocations shall be into the smallest numbered G
or C set for which there is an escape sequence defined in the entry". NOTE
1: G0 is the smallest numbered G set, then G1, G2 and G3; C0 is the
smallest numbered C set, then C1. NOTE 2 gives every character its entry,
so a value (a list of `Elem`) names the entry of each character, and 11.4
then leaves one coding:

* A character whose entry is designated is coded with no escape sequence.
  If the element it is designated as is not in GL, it is invoked there by
  its locking shift.
* A character whose entry is not designated is preceded by the entry's
  escape sequence for the smallest numbered element it has one for, then by
  the locking shift that invokes that element, if it is not in GL. The
  designation comes before the shift, as in the assumed sequences of Table
  3 (ESC 2/8 7/5 LS0).
* A control function whose set is not designated is preceded by the set's
  escape sequence. Designating a control set invokes it (ECMA-35 7.3).

X.690 7.4 allows no alternative encoding, so nothing else occurs: no escape
sequence or shift a character does not need, none at the end, and no shift
that invokes the element already in GL.

The locking shift is the cell of a control set designated at that point. A
value has no DER coding where it needs a shift that no designated control
set has: 11.4 allows an escape sequence only for the entry of a character,
and a shift is not a character. Every 94 and 94×94 set has a sequence for
G0 and every 96 set one for G1 (ECMA-35 14.3.2 Table 6), so the DER coding
never designates G2 or G3 and has no single shift. Invoking G1 in GR would
take LS1R, which no entry specifies (see the top of this file); LS1 invokes
it in GL. -/

/-- The element (0 to 3) where registration `r` is designated, if any. -/
def State.find? (st : State) (r : Nat) : Option Nat :=
  [0, 1, 2, 3].find? fun i => st.g i == some r

/-- X.690 11.4: the escape sequence that designates registration `r` into
the smallest numbered element for which its entry has one. -/
def Register.lowest? (reg : Register) (T : StringType) (r : Nat) : Option Designation :=
  [0, 1, 2, 3].findSome? fun i =>
    reg.designations.find? fun d => d.entry == r && d.element == i && T.defines r d.kind

/-- The octets of columns 00, 01, 08 and 09, in order. -/
def controlOctets : List Nat := List.range 0x20 ++ (List.range 0x20).map (· + 0x80)

/-- The octet that is the control function `f` of registration `r` in the
control sets designated. -/
def State.octet? (reg : Register) (st : State) (f : Nat × ControlFn) : Option Nat :=
  controlOctets.find? fun b => st.function reg b == some f

/-- The octet that is the locking shift for element `i` in the control sets
designated. -/
def State.lockingShift? (reg : Register) (st : State) (i : Nat) : Option Nat :=
  controlOctets.find? fun b => (st.function reg b).map (·.2) == some (.lockingShift i)

/-- Invoke element `i` in GL: nothing when it is there already, else its
locking shift (ECMA-35 8.3.1). -/
def State.invoke (reg : Register) (st : State) (i : Nat) : Option (List Nat × State) :=
  if st.gl == i then some ([], st)
  else (st.lockingShift? reg i).map fun b => ([b], { st with gl := i })

/-- SPACE 2/0 or DELETE 7/15 (`b`): coded in GL while a 94 or 94×94 set is
there (ECMA-35 8.3.1). While a 96 set is in GL, where 2/0 and 7/15 are its
own characters, G0 (always a 94 or 94×94 set) is invoked first. -/
def spaceDelete (reg : Register) (st : State) (b : Nat) : Option (List Nat × State) :=
  match st.set? reg st.gl with
  | some (_, e) =>
    if e.kind != .g96 then some ([b], st)
    else
      match st.set? reg 0 with
      | some (_, e0) =>
        if e0.kind != .g96 then (st.invoke reg 0).map fun (pre, st') => (pre ++ [b], st')
        else none
      | none => none
  | none => none

/-- The control set of registration `r` in place: nothing when it is the C0
or C1 set designated, else its escape sequence. -/
def controlSet (reg : Register) (T : StringType) (st : State) (r : Nat) :
    Option (List Nat × State) :=
  if st.c0 == some r || st.c1 == some r then some ([], st)
  else
    match reg.lowest? T r with
    | some d =>
      if d.kind.isGraphic then none
      else some (0x1B :: d.octets, st.designate d.kind d.element r)
    | none => none

/-- The DER octets for one element in state `st`, and the state after. -/
def derStep (reg : Register) (T : StringType) (st : State) : Elem → Option (List Nat × State)
  | .space => spaceDelete reg st 0x20
  | .delete => if T.delete then spaceDelete reg st 0x7F else none
  | .graphic r cells =>
    match st.find? r with
    | some i => (st.invoke reg i).map fun (pre, st') => (pre ++ cells, st')
    | none =>
      match reg.lowest? T r with
      | some d =>
        if d.kind.isGraphic then
          ((st.designate d.kind d.element r).invoke reg d.element).map
            fun (pre, st') => (0x1B :: d.octets ++ pre ++ cells, st')
        else none
      | none => none
  -- The control is its own octet.
  | .control r b => (controlSet reg T st r).map fun (pre, st') => (pre ++ [b], st')
  -- CSI, then the sequence (ECMA-48 5.4).
  | .controlSequence r ps is f =>
    match controlSet reg T st r with
    | some (pre, st') =>
      (st'.octet? reg (r, .csi)).map fun b => (pre ++ b :: ps ++ is ++ [f], st')
    | none => none

/-- The one DER coding of the elements `es` from state `st` (X.690 11.4,
7.4). -/
def derCoding (reg : Register) (T : StringType) : State → List Elem → Option (List Nat)
  | _, [] => some []
  | st, e :: rest =>
    match derStep reg T st e with
    | none => none
    | some (out, st') => (derCoding reg T st' rest).map (out ++ ·)

/-! ## Contents octets and their value -/

/-- Under the basic encoding rules, contents `c` code the characters `es`
(X.690 8.23.5): they read as `es` from the initial state of Table 3, with
either single-shift area, and `es` meet the combination rules of the
entries. -/
def Ber (reg : Register) (T : StringType) (c : List Nat) (es : List Elem) : Prop :=
  (T.reads reg .gl c = some es ∨ T.reads reg .gr c = some es) ∧ combining es = true

/-- Under the distinguished encoding rules, contents `c` code the characters
`es`: they read as `es`, `es` meet the combination rules, and `c` is exactly
the coding X.690 11.4 and 7.4 leave. That coding has no single shift, so
the single-shift area plays no part; GL is used. -/
def Der (reg : Register) (T : StringType) (c : List Nat) (es : List Elem) : Prop :=
  T.reads reg .gl c = some es ∧ combining es = true ∧
    derCoding reg T T.initial es = some c

/-! ## Examples -/

/-- ECMA-48 clause 9 permits high-bit CSI aliases that Teletex coding
excludes. -/
example : teletexCsiSyntax [0xB0] [0xA0] 0xCB = false ∧
    csiSyntax [0xB0] [0xA0] 0xCB = true := by decide

/-- T.61 excludes a leading zero even when the parameter value is valid. -/
example : teletexCsiSyntax [0x30, 0x30] [0x20] 0x4B = false ∧
    csiSyntax [0x30, 0x30] [0x20] 0x4B = true := by decide

end Charsets.Iso2022
