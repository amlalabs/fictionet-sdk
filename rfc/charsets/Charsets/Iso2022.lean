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
* `Ber`, `Der`: contents octets and the value they code. `IsBer`, `IsDer`:
  octets that code some value; both are decidable.
* `csiMeaning`, `Elem.character`, `Elem.Same`, `SameString`: the control
  function a control sequence represents, and so which spellings of a
  control sequence are the same character. No clause fixes one spelling for
  DER; see "What X.690 7.4 fixes for a string".
* `read_derCoding`: over a sound register (`Register.Sound`), the DER
  coding of a value of the type (`StringType.elemOk`) reads back as that
  value. `held_sound`, `teletex_der_reads`: so it does for TeletexString.
* Examples at the end: the assumed escape sequences of X.690 Table 3
  written out, a designation into a higher numbered set, and others, each
  read under the basic encoding rules and refused as DER.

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
* no ESC Fe form of a C1 control function: the held C1 registration 107
  specifies columns 08 and 09, and lists only its designation escape.
  ECMA-35 8.5.2 also permits a version using ESC Fe in an 8-bit code;
  this module does not model that alternative for other registrations;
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
(T.61 E.3.2). For SGR, E.3.2.2 note 5 forbids combining the default
parameter value with another value. Private parameter strings have no standardized numeric meaning
(ISO/IEC 6429 5.4.1 b)). The wider high-bit aliases of ISO/IEC 6429 clause 9
remain available to UCS strings through `csiSyntax`. -/
def teletexCsiSyntax (params intermediates : List Nat) (final : Nat) : Bool :=
  csiSyntax params intermediates final &&
  params.all (· < 0x80) && intermediates.all (· < 0x80) && final < 0x80 &&
  (params.head?.any (· ≥ 0x3C) ||
    (csiFields params).all (fun field => match field with
      | 0x30 :: d :: _ => !(0x30 ≤ d && d ≤ 0x39)
      | _ => true)) &&
  (params.head?.any (· ≥ 0x3C) || intermediates != [] || final != 0x6D ||
    (let defaults := (csiFields params).map (csiSelection (some 0) (· == 0))
     defaults.all id || defaults.all (!·)))

/-! ## The control function a control sequence represents

A control sequence is a coded representation, and the control function is
what it represents. ECMA-48 4.2.25: a control sequence is "A string of bit
combinations starting with the control function CONTROL SEQUENCE INTRODUCER
(CSI), and used for the coded representation of control functions with or
without parameters." 5.4.3: "each parameter sub-string corresponds to one
parameter and represents the value of that parameter." So a control
function with parameters is its intermediate and final bytes, which
identify it (5.4), and the values of its parameters. Several parameter
strings represent the same values:

* 5.4.2 e): "An empty parameter sub-string represents a default value which
  depends on the control function." 4.2.30: a default is "A value or a
  state that is to be assumed when no value or state is explicitly
  specified." 8.3 gives the default of each parameter (`csiDefault`). So an
  empty sub-string and the default written out represent the same value.
  T.61 3.3.3.4 says so for SHS: "all terminals must be able to receive text
  containing SHS with parameter value "0" and SHS without a parameter
  value", and ECMA-48 2.3.3 for every receiving device: "the identified
  selection shall include the default value both in explicit and in
  implicit representations."
* 5.4.2 f): "In each parameter sub-string, leading bit combinations 03/00
  are not significant and may be omitted."
* 5.4.2 g): a separator at the start or the end of the string, or next to
  another, has an empty sub-string beside it. `csiFields` reads it so.
* 5.4.2 h): "if the last parameter sub-string(s) is empty, the separator
  preceding it may be omitted". Annex B.2 shows `6;` as "Two parameters, the
  first having the value 6 and the second taking the default value" with
  the note that the separator may be omitted. So trailing parameters that
  take their default may be left out. The clause does not except the
  functions with a variable number of parameters, and neither does this
  module: for SGR, `4;0`, `4;` and `4` are one function.
* 5.4.2 a) and b): a sub-string "represents a number in decimal notation",
  and 03/10 may "separate the fractional part of a decimal number from the
  integer part". Read that way (as `csiDecimalParts` does), a number is the
  same with or without zeros at the end of its fraction, and `csiInteger`
  already takes `0:0` for 0.

5.4.1 b): a parameter string that starts with 03/12 to 03/15 is for private
use, "Its format and meaning are not defined by this Standard". No clause
makes two such strings the same, so each is its own value. A control
function with a private final byte (07/00 to 07/14) has a parameter string
in the format of 5.4.2 when it does not start with 03/12 to 03/15, but the
standard gives it no defaults: an empty sub-string there is a default that
is not known, the same wherever it stands, and different from every number.
A sub-string that is not a decimal number as read here (5.4.2 b) defines no
other use of the separator) is told apart by its bytes, without the leading
zeros of f). -/

/-- ECMA-48 8.3: the default value of parameter `i` (the first is 0) of the
control function with these intermediate bytes and this final byte, from the
"Parameter default value" line of each definition. `none` where the
definition says "No parameter default value", where the function has no
such parameter, and for private final bytes. The functions with any number
of parameters (CTC, DAQ, SGR, JFY, QUAD, SAPV) have the one default for
each of them. -/
def csiDefault (intermediates : List Nat) (final : Nat) (i : Nat) : Option Nat :=
  let one (d : Nat) : Option Nat := if i = 0 then some d else none
  let two (a b : Nat) : Option Nat :=
    if i = 0 then some a else if i = 1 then some b else none
  match intermediates, final with
  -- ICH, CUU, CUD, CUF, CUB, CNL, CPL, CHA, CHT, IL, DL, DCH, SU, SD, NP,
  -- PP, ECH, CVT, CBT, HPA, HPR, REP, VPA, VPR, HPB, VPB: Pn = 1.
  | [], 0x40 | [], 0x41 | [], 0x42 | [], 0x43 | [], 0x44 | [], 0x45
  | [], 0x46 | [], 0x47 | [], 0x49 | [], 0x4C | [], 0x4D | [], 0x50
  | [], 0x53 | [], 0x54 | [], 0x55 | [], 0x56 | [], 0x58 | [], 0x59
  | [], 0x5A | [], 0x60 | [], 0x61 | [], 0x62 | [], 0x64 | [], 0x65
  | [], 0x6A | [], 0x6B => one 1
  -- CUP, CPR, HVP: Pn1 = 1; Pn2 = 1.
  | [], 0x48 | [], 0x52 | [], 0x66 => two 1 1
  -- ED, EL, EF, EA, SEE, SRS, PTX, SDS, SIMD, DA, TBC, MC, DSR: Ps = 0.
  | [], 0x4A | [], 0x4B | [], 0x4E | [], 0x4F | [], 0x51 | [], 0x5B
  | [], 0x5C | [], 0x5D | [], 0x5E | [], 0x63 | [], 0x67 | [], 0x69
  | [], 0x6E => one 0
  -- CTC, SGR, DAQ: Ps = 0, any number of parameters. SM and RM (06/08,
  -- 06/12) have no default.
  | [], 0x57 | [], 0x6D | [], 0x6F => some 0
  -- SL, SR, PPA, PPR, PPB: Pn = 1.
  | [0x20], 0x40 | [0x20], 0x41 | [0x20], 0x50 | [0x20], 0x51
  | [0x20], 0x52 => one 1
  -- SSU, PFS, SHS, SVS, SPQR, PEC, SACS, GCC, SCO, SRCS: 0.
  | [0x20], 0x49 | [0x20], 0x4A | [0x20], 0x4B | [0x20], 0x4C
  | [0x20], 0x58 | [0x20], 0x5A | [0x20], 0x5C | [0x20], 0x5F
  | [0x20], 0x65 | [0x20], 0x66 => one 0
  | [0x20], 0x42 => two 100 100                         -- GSM
  -- FNT, SPD, SEF: Ps1 = 0; Ps2 = 0.
  | [0x20], 0x44 | [0x20], 0x53 | [0x20], 0x59 => two 0 0
  -- JFY, QUAD, SAPV: Ps = 0, any number of parameters.
  | [0x20], 0x46 | [0x20], 0x48 | [0x20], 0x5D => some 0
  -- TCC: "No parameter default value for Pn1", Pn2 = 32.
  | [0x20], 0x63 => if i = 1 then some 32 else none
  -- GSS, TSS, SPI, IGS, IDCS, DTA, SLH, SLL, FNK, SSW, STAB, TATE, TALE,
  -- TAC, TSR, SCS, SLS, SPH, SPL, SCP: no default.
  | _, _ => none

/-- `csiParameters` allows an empty sub-string exactly where `csiDefault`
has a default: for every final byte of Tables 3 and 4, the empty parameter
string is allowed when the first parameter has a default, and two empty
sub-strings when the first two have. -/
theorem csiDefault_agrees : ∀ f < 0x70,
    csiParameters [] [] f = (csiDefault [] f 0).isSome ∧
    csiParameters [] [0x20] f = (csiDefault [0x20] f 0).isSome ∧
    csiParameters [0x3B] [] f = ((csiDefault [] f 0).isSome && (csiDefault [] f 1).isSome) ∧
    csiParameters [0x3B] [0x20] f =
      ((csiDefault [0x20] f 0).isSome && (csiDefault [0x20] f 1).isSome) := by
  decide +kernel

/-- The value of one parameter (ECMA-48 5.4.3). -/
inductive CsiValue where
  /-- A number in decimal notation (5.4.2 a)): its integer part, and the
  digits of its fraction (bit combinations 03/00 to 03/09) without zeros at
  the end. -/
  | number (whole : Nat) (fraction : List Nat)
  /-- The default of a function for which the standard gives none (a
  private final byte). -/
  | unspecified
  /-- A sub-string that is not a decimal number as read here: its bytes
  without leading zeros. -/
  | other (bytes : List Nat)
  deriving DecidableEq, Repr

/-- ECMA-48 5.4.2 f): the sub-string without its leading 03/00. A zero that
no digit follows stays: it is the zero value, or the integer part before a
separator. -/
def csiStripZeros : List Nat → List Nat
  | b :: d :: rest =>
    if b = 0x30 ∧ 0x30 ≤ d ∧ d ≤ 0x39 then csiStripZeros (d :: rest) else b :: d :: rest
  | field => field

/-- The value a parameter sub-string represents, for a parameter with this
default (ECMA-48 5.4.2 a), b), e), f)). -/
def csiValue (default : Option Nat) (field : List Nat) : CsiValue :=
  if field.isEmpty then
    match default with
    | some d => .number d []
    | none => .unspecified
  else
    match csiDecimalParts field with
    | some (n, fraction) => .number n (fraction.reverse.dropWhile (· == 0x30)).reverse
    | none => .other (csiStripZeros field)

/-- The values of the sub-strings, the first being parameter `i`. -/
def csiValuesFrom (default : Nat → Option Nat) : Nat → List (List Nat) → List CsiValue
  | _, [] => []
  | i, field :: fields => csiValue (default i) field :: csiValuesFrom default (i + 1) fields

/-- ECMA-48 5.4.2 h): the values without the last ones that are the default
of their parameter, the first being parameter `i`. -/
def csiTrim (default : Nat → Option Nat) : Nat → List CsiValue → List CsiValue
  | _, [] => []
  | i, v :: vs =>
    match csiTrim default (i + 1) vs with
    | [] => if v = csiValue (default i) [] then [] else [v]
    | rest => v :: rest

/-- What a parameter string represents. -/
inductive CsiParameters where
  /-- The parameter values in order, up to the last one that is not the
  default of its parameter (ECMA-48 5.4.2). -/
  | values (vs : List CsiValue)
  /-- A private parameter string, as its bytes (ECMA-48 5.4.1 b)). -/
  | privateUse (bytes : List Nat)
  deriving DecidableEq, Repr

/-- The parameter values that the parameter bytes represent for the control
function with these intermediate bytes and this final byte. Two parameter
strings of one function represent the same values exactly when this is the
same for both. -/
def csiMeaning (params intermediates : List Nat) (final : Nat) : CsiParameters :=
  if params.head?.any (· ≥ 0x3C) then .privateUse params
  else
    let default := csiDefault intermediates final
    .values (csiTrim default 0 (csiValuesFrom default 0 (csiFields params)))

/-- T.61 3.3.3.4: SHS (CSI Ps 02/00 04/11) "with parameter value "0" and SHS
without a parameter value" are the same function. So is `0:0`. SHS with
parameter value 1 is another. -/
example : csiMeaning [] [0x20] 0x4B = csiMeaning [0x30] [0x20] 0x4B ∧
    csiMeaning [] [0x20] 0x4B = csiMeaning [0x30, 0x3A, 0x30] [0x20] 0x4B ∧
    csiMeaning [] [0x20] 0x4B ≠ csiMeaning [0x31] [0x20] 0x4B := by decide

/-- ECMA-48 8.3.21, CUP (CSI Pn1;Pn2 04/08) with defaults 1 and 1: no
parameter string, `1;1`, `1`, `;1`, `1;` and `;` are the same function. `2;1`
is `2`. `;2` is not `2`: a parameter before a given one keeps its separator
(5.4.2 h)). -/
example : csiMeaning [] [] 0x48 = csiMeaning [0x31, 0x3B, 0x31] [] 0x48 ∧
    csiMeaning [] [] 0x48 = csiMeaning [0x31] [] 0x48 ∧
    csiMeaning [] [] 0x48 = csiMeaning [0x3B, 0x31] [] 0x48 ∧
    csiMeaning [] [] 0x48 = csiMeaning [0x31, 0x3B] [] 0x48 ∧
    csiMeaning [] [] 0x48 = csiMeaning [0x3B] [] 0x48 ∧
    csiMeaning [0x32, 0x3B, 0x31] [] 0x48 = csiMeaning [0x32] [] 0x48 ∧
    csiMeaning [0x3B, 0x32] [] 0x48 ≠ csiMeaning [0x32] [] 0x48 := by decide

/-- ECMA-48 Annex B.2: `0007` is "A parameter having the value 7" (here of
CUU). The fraction `7:50` is `7:5` and not `7:05`. -/
example : csiMeaning [0x30, 0x30, 0x30, 0x37] [] 0x41 = csiMeaning [0x37] [] 0x41 ∧
    csiMeaning [0x37, 0x3A, 0x35, 0x30] [] 0x41 = csiMeaning [0x37, 0x3A, 0x35] [] 0x41 ∧
    csiMeaning [0x37, 0x3A, 0x35] [] 0x41 ≠ csiMeaning [0x37, 0x3A, 0x30, 0x35] [] 0x41 := by
  decide

/-- SGR (CSI Ps... 06/13, default 0): `4`, `4;` and `4;0` are one function;
`0;4` is another. GSM has defaults 100 and 100; the second parameter of TCC
has default 32. -/
example : csiMeaning [0x34] [] 0x6D = csiMeaning [0x34, 0x3B] [] 0x6D ∧
    csiMeaning [0x34] [] 0x6D = csiMeaning [0x34, 0x3B, 0x30] [] 0x6D ∧
    csiMeaning [0x30, 0x3B, 0x34] [] 0x6D ≠ csiMeaning [0x34] [] 0x6D ∧
    csiMeaning [0x31, 0x30, 0x30, 0x3B, 0x31, 0x30, 0x30] [0x20] 0x42 = csiMeaning [] [0x20] 0x42 ∧
    csiMeaning [0x35, 0x3B, 0x33, 0x32] [0x20] 0x63 = csiMeaning [0x35] [0x20] 0x63 := by decide

/-- Private parameter strings are told apart by their bytes (ECMA-48 5.4.1
b)). A private final byte has no default: `0` is not the empty string, but a
trailing separator still goes (5.4.2 h)). -/
example : csiMeaning [0x3D, 0x33] [] 0x41 ≠ csiMeaning [0x3D, 0x30, 0x33] [] 0x41 ∧
    csiMeaning [0x30] [] 0x70 ≠ csiMeaning [] [] 0x70 ∧
    csiMeaning [0x35, 0x3B] [] 0x70 = csiMeaning [0x35] [] 0x70 := by decide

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
(designations and shifts) select tables and are not characters. A control
sequence is kept as it is spelled: the character is the control function it
represents (`Elem.character`), and two spellings of one function are the
same character (`Elem.Same`). -/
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
  /-- A control sequence, one spelling of a control function with
  parameters: the registration of the control set whose CSI introduces it,
  then parameter bytes, intermediate bytes and the final byte (ECMA-48
  5.4). -/
  | controlSequence (reg : Nat) (params : List Nat) (intermediates : List Nat) (final : Nat)
  deriving DecidableEq, Repr

def Elem.isControl : Elem → Bool
  | .control _ _ => true
  | .controlSequence _ _ _ _ => true
  | _ => false

def Elem.isControlSequence : Elem → Bool
  | .controlSequence _ _ _ _ => true
  | _ => false

/-! ## The characters of a value (X.680 3.8.1, 3.8.2, 41, 51.5.4)

X.680 41: the values of a restricted character string type are "sequences
of zero, one or more characters from some specified collection of
characters", for TeletexString the collection of its registrations (Table
8). X.680 3.8.1: an abstract character is "An abstract value which is used
for the organization, control or representation of textual data." ECMA-48
4.2.13 has the same words for a character, "A member of a set of elements
used for the organization, control or representation of data", and 4.2.24
makes a control function one: "An element of a character set that effects
the recording, processing, transmission, or interpretation of data, and
that has a coded representation consisting of one or more bit
combinations." T.61, the origin of registration 107, counts the functions
with parameters among "the control functions of the repertoire" (4.2.3.1):
"Control functions with parameters: Each of these control functions is
represented by a control sequence" (4.2.3.1 c)).

So the character is the control function with its parameter values, and
the control sequence is how it is coded. X.680 3.8.2: an abstract value is
defined "independently of how it is represented in any encoding". Two
control sequences that represent one function with the same parameter
values (`csiMeaning`) are therefore the same character of the string.

SIZE. X.680 51.5.4 measures a character string in characters, and its NOTE
says the count "shall be clearly distinguished from a count of octets" and
"shall be interpreted according to the definition of the collection of
characters used in the type, in particular, in relation to references to
the standards, tables or registration numbers in a register". By the
clauses above a control function with its parameters is one character of
that collection, so it counts as one, whatever its parameter string. A
value here has one `Elem` for it, and the length of the list is the SIZE
(`SameString.length_eq`). -/

/-- An abstract character of a register-defined string (X.680 3.8.1). -/
inductive Character where
  | space
  | delete
  /-- A graphic character: its registration and cell. -/
  | graphic (reg : Nat) (cell : List Nat)
  /-- A control function that is a cell of a control set. -/
  | control (reg : Nat) (cell : Nat)
  /-- A control function with parameters: the registration of the control
  set whose CSI introduces it, the intermediate and final bytes that
  identify the function (ECMA-48 5.4), and its parameter values. -/
  | function (reg : Nat) (intermediates : List Nat) (final : Nat) (parameters : CsiParameters)
  deriving DecidableEq, Repr

/-- The character an element is. Only control sequences have more than one
spelling. -/
def Elem.character : Elem → Character
  | .space => .space
  | .delete => .delete
  | .graphic r cell => .graphic r cell
  | .control r cell => .control r cell
  | .controlSequence r ps is f =>
      .function r (is.map (· % 0x80)) (f % 0x80)
        (csiMeaning (ps.map (· % 0x80)) (is.map (· % 0x80)) (f % 0x80))

/-- Two elements are the same character. -/
def Elem.Same (x y : Elem) : Prop := x.character = y.character

instance (x y : Elem) : Decidable (x.Same y) := by unfold Elem.Same; infer_instance

theorem Elem.same_equivalence : Equivalence Elem.Same :=
  ⟨fun _ => rfl, fun h => Eq.symm h, fun h h' => Eq.trans h h'⟩

/-- Two lists of elements are the same string of characters: the same
characters in the same order. -/
def SameString (a b : List Elem) : Prop := a.map Elem.character = b.map Elem.character

instance (a b : List Elem) : Decidable (SameString a b) := by unfold SameString; infer_instance

theorem sameString_equivalence : Equivalence SameString :=
  ⟨fun _ => rfl, fun h => Eq.symm h, fun h h' => Eq.trans h h'⟩

/-- X.680 51.5.4: a string has the same number of characters however its
control functions are spelled. -/
theorem SameString.length_eq {a b : List Elem} (h : SameString a b) : a.length = b.length := by
  have := congrArg List.length h
  simpa using this

/-- An element that is not a control sequence is the same character as
itself only. -/
theorem Elem.Same.eq_of_plain {x y : Elem} (h : x.Same y)
    (hx : x.isControlSequence = false) : x = y := by
  cases x <;> cases y <;> simp_all [Elem.Same, Elem.character, Elem.isControlSequence]

/-- A string without control sequences has one spelling. -/
theorem SameString.eq_of_plain : ∀ {a b : List Elem}, SameString a b →
    (∀ x ∈ a, x.isControlSequence = false) → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp [SameString] at h
  | _ :: _, [], h, _ => by simp [SameString] at h
  | x :: a, y :: b, h, hp => by
    simp only [SameString, List.map_cons, List.cons.injEq] at h
    rw [Elem.Same.eq_of_plain h.1 (hp x (List.mem_cons_self ..)),
      SameString.eq_of_plain (a := a) h.2 (fun z hz => hp z (List.mem_cons_of_mem _ hz))]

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
  graphics : List (Nat × Nat)
  c0 : Option Nat
  c1 : Option Nat
  gl : Nat

/-- Current designations, one row per configured element. Replacing a row
does not retain a chain of prior function updates. -/
def State.g (st : State) (i : Nat) : Option Nat :=
  (st.graphics.find? (fun row => row.1 == i)).map (·.2)

/-- X.690 8.23.5.2, Table 3: the assumed G0, invoked in GL, and the assumed
C0 and C1. -/
def StringType.initial (T : StringType) : State :=
  ⟨[(0, T.g0)], T.c0, T.c1, 0⟩

/-- Entry `r` of kind `k` designated as element `i` (ECMA-35 14.2, 14.3: it
supersedes the set that was there). -/
def State.designate (st : State) (k : Kind) (i r : Nat) : State :=
  match k with
  | .c0 => { st with c0 := some r }
  | .c1 => { st with c1 := some r }
  | _ => { st with graphics := (i, r) :: st.graphics.filter (fun row => row.1 != i) }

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

/-- ECMA-48 clause 9: the high-bit counterpart of a parameter,
intermediate or final byte has the same syntactic role. -/
def csiByte (lo hi b : Nat) : Bool := b < 0x100 && inRange lo hi (b % 0x80)

/-- The control sequence after CSI of registration `r` (ECMA-48 5.4 and
9): parameter, intermediate and final bytes, including their high-bit
counterparts when the type allows them. T.61 still restricts its bytes to
the low columns through `teletexCsiSyntax`. -/
def csiElem (T : StringType) (r : Nat) (rest : List Nat) : Option (Elem × List Nat) :=
  let ps := rest.takeWhile (csiByte 0x30 0x3F)
  let r1 := rest.drop ps.length
  let is := r1.takeWhile (csiByte 0x20 0x2F)
  match r1.drop is.length with
  | f :: r2 =>
    if csiByte 0x40 0x7E f && T.csi ps is f then some (.controlSequence r ps is f, r2) else none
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

/-- The control set designated as the element a set of kind `k` goes to: C0
for a primary set, C1 for a supplementary set. -/
def State.control? (st : State) : Kind → Option Nat
  | .c0 => st.c0
  | .c1 => st.c1
  | _ => none

/-- The control set of registration `r` in place: nothing when it is
designated already, else its escape sequence. -/
def controlSet (reg : Register) (T : StringType) (st : State) (r : Nat) :
    Option (List Nat × State) :=
  match reg.entry? r with
  | some e =>
    if e.kind.isGraphic then none
    else if st.control? e.kind == some r then some ([], st)
    else
      match reg.lowest? T r with
      | some d =>
        if d.kind == e.kind then some (0x1B :: d.octets, st.designate d.kind d.element r)
        else none
      | none => none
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

/-! ## What makes a value, and a register the theorems hold for -/

/-- The octets a cell of a set of kind `k` has in GL: one in 2/1 to 7/14 for
a 94 set, one in 2/0 to 7/15 for a 96 set, two in 2/1 to 7/14 for a 94×94
set (ECMA-35 6.3.1). -/
def Kind.cellShape : Kind → List Nat → Bool
  | .g94, [b] => inRange 0x21 0x7E b
  | .g96, [b] => inRange 0x20 0x7F b
  | .g94x94, [b, b2] => inRange 0x21 0x7E b && inRange 0x21 0x7E b2
  | _, _ => false

/-- The octets a control set of kind `k` has: columns 00 and 01 without
ESCAPE for a C0 set, columns 08 and 09 for a C1 set (ECMA-35 6.4.1). -/
def Kind.controlCell : Kind → Nat → Bool
  | .c0, b => b < 0x20 && b != 0x1B
  | .c1, b => inRange 0x80 0x9F b
  | _, _ => false

/-- No designating escape sequence of the register starts another one
(ECMA-35 13.1: the intermediate and final bytes determine the function). -/
def Register.prefixFree (reg : Register) : Bool :=
  reg.designations.all fun a => reg.designations.all fun b =>
    !a.octets.isPrefixOf b.octets || a == b

/-- A register the code structure can be read from: its escape sequences
tell its entries apart, and the cells of each graphic set lie where a set
of its kind has cells. -/
structure Register.Sound (reg : Register) : Prop where
  prefixFree : reg.prefixFree = true
  cells : ∀ n e, reg.entry? n = some e → ∀ cs, e.assigned cs = true → e.kind.cellShape cs = true

/-- `x` is a character of the type: SPACE, DELETE where the type has it, a
character of a graphic set that defines the type, a control character of a
control set that defines it, or a control sequence the type allows. -/
def StringType.elemOk (T : StringType) (reg : Register) : Elem → Bool
  | .space => true
  | .delete => T.delete
  | .graphic r cells =>
    match reg.entry? r with
    | some e => e.kind.isGraphic && T.defines r e.kind && e.assigned cells
    | none => false
  | .control r b =>
    match reg.entry? r with
    | some e => T.defines r e.kind && e.kind.controlCell b && e.control b == some .character
    | none => false
  | .controlSequence r ps is f =>
    match reg.entry? r with
    | some e =>
      T.defines r e.kind && !e.kind.isGraphic && ps.all (csiByte 0x30 0x3F) &&
        is.all (csiByte 0x20 0x2F) && csiByte 0x40 0x7E f && T.csi ps is f
    | none => false

/-! ## The DER coding reads back -/

theorem inRange_iff {a b n : Nat} : inRange a b n = true ↔ a ≤ n ∧ n ≤ b := by
  simp [inRange]

theorem inRange_false {a b n : Nat} (h : n < a ∨ b < n) : inRange a b n = false :=
  Bool.eq_false_iff.2 fun h' => by have := inRange_iff.1 h'; omega

theorem Register.designation?_append {reg : Register} (h : reg.prefixFree = true)
    {T : StringType} {d : Designation} (hd : d ∈ reg.designations)
    (hT : T.defines d.entry d.kind = true) (tail : List Nat) :
    reg.designation? T (d.octets ++ tail) = some d := by
  have hpre : d.octets <+: d.octets ++ tail := List.prefix_append _ _
  unfold Register.designation?
  cases hf : reg.designations.find?
      (fun x => T.defines x.entry x.kind && x.octets.isPrefixOf (d.octets ++ tail)) with
  | none =>
    have := List.find?_eq_none.1 hf d hd
    simp [hT, List.isPrefixOf_iff_prefix.2 hpre] at this
  | some x =>
    have hx := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, List.isPrefixOf_iff_prefix] at hp
    simp only [Register.prefixFree, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      beq_iff_eq] at h
    rcases Nat.le_total x.octets.length d.octets.length with hl | hl
    · have := List.prefix_of_prefix_length_le hp.2 hpre hl
      rcases h x hx d hd with h1 | h1
      · rw [List.isPrefixOf_iff_prefix.2 this] at h1
        cases h1
      · rw [h1]
    · have := List.prefix_of_prefix_length_le hpre hp.2 hl
      rcases h d hd x hx with h1 | h1
      · rw [List.isPrefixOf_iff_prefix.2 this] at h1
        cases h1
      · rw [h1]

theorem Register.lowest?_spec {reg : Register} {T : StringType} {r : Nat} {d : Designation}
    (h : reg.lowest? T r = some d) :
    d ∈ reg.designations ∧ d.entry = r ∧ T.defines r d.kind = true := by
  unfold Register.lowest? at h
  obtain ⟨i, _, hi⟩ := List.exists_of_findSome?_eq_some h
  have hp := List.find?_some hi
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨List.mem_of_find?_eq_some hi, hp.1.1, hp.2⟩

theorem State.function_esc (reg : Register) (st : State) : st.function reg 0x1B = none := by
  simp [State.function]

theorem State.function_ne_esc {reg : Register} {st : State} {b : Nat} {x : Nat × ControlFn}
    (h : st.function reg b = some x) : (b == 0x1B) = false := by
  refine beq_eq_false_iff_ne.2 fun hb => ?_
  rw [hb, State.function_esc] at h
  cases h

theorem State.function_gl (reg : Register) (st : State) {b : Nat}
    (h : inRange 0x20 0x7F b = true) : st.function reg b = none := by
  have hb := inRange_iff.1 h
  have h1 : (b == 0x1B) = false := beq_eq_false_iff_ne.2 (by omega)
  have h2 : ¬ b < 0x20 := by omega
  have h3 : inRange 0x80 0x9F b = false := inRange_false (by omega)
  simp [State.function, h1, h2, h3]

/-- The cell of the designated control set of an entry is what the entry
says. -/
theorem State.function_of_control {reg : Register} {st : State} {r b : Nat} {e : Entry}
    (he : reg.entry? r = some e) (hc : e.kind.controlCell b = true)
    (hst : st.control? e.kind = some r) :
    st.function reg b = (e.control b).map fun f => (r, f) := by
  cases hk : e.kind <;> rw [hk] at hc hst <;>
    simp only [Kind.controlCell, State.control?, Bool.and_eq_true, bne_iff_ne, ne_eq,
      decide_eq_true_eq, Bool.false_eq_true] at hc hst
  · have h1 : (b == 0x1B) = false := beq_eq_false_iff_ne.2 hc.2
    simp [State.function, h1, hc.1, hst, he]
  · have hb := inRange_iff.1 hc
    have h1 : (b == 0x1B) = false := beq_eq_false_iff_ne.2 (by omega)
    have h2 : ¬ b < 0x20 := by omega
    simp [State.function, h1, h2, hc, hst, he]

section
variable {reg : Register} {T : StringType} {area : SsArea}

theorem read_nil (fuel : Nat) (st : State) : read reg T area fuel st [] = some [] := by
  cases fuel <;> rfl

theorem read_esc {d : Designation} (hd : ∀ tail, reg.designation? T (d.octets ++ tail) = some d)
    (f : Nat) (st : State) (tail : List Nat) :
    read reg T area (f + 1) st (0x1B :: (d.octets ++ tail)) =
      read reg T area f (st.designate d.kind d.element d.entry) tail := by
  simp [read, hd tail]

theorem read_character {st : State} {b r : Nat} (h : st.function reg b = some (r, .character))
    (f : Nat) (tail : List Nat) :
    read reg T area (f + 1) st (b :: tail) =
      (read reg T area f st tail).map (.control r b :: ·) := by
  simp [read, State.function_ne_esc h, h]

theorem read_lockingShift {st : State} {b r i : Nat}
    (h : st.function reg b = some (r, .lockingShift i)) (f : Nat) (tail : List Nat) :
    read reg T area (f + 1) st (b :: tail) = read reg T area f { st with gl := i } tail := by
  simp [read, State.function_ne_esc h, h]

theorem read_csi {st : State} {b r : Nat} {x : Elem} {rest rest' : List Nat}
    (h : st.function reg b = some (r, .csi)) (hx : csiElem T r rest = some (x, rest'))
    (f : Nat) :
    read reg T area (f + 1) st (b :: rest) = (read reg T area f st rest').map (x :: ·) := by
  simp [read, State.function_ne_esc h, h, hx]

theorem read_gl {st : State} {b r : Nat} {e : Entry} {x : Elem} {rest rest' : List Nat}
    (hb : inRange 0x20 0x7F b = true) (hs : st.set? reg st.gl = some (r, e))
    (hx : glElem T r e b rest = some (x, rest')) (f : Nat) :
    read reg T area (f + 1) st (b :: rest) = (read reg T area f st rest').map (x :: ·) := by
  have h1 : (b == 0x1B) = false := beq_eq_false_iff_ne.2 (by have := inRange_iff.1 hb; omega)
  simp [read, h1, State.function_gl reg st hb, hb, hs, hx]

/-- A cell of a graphic set reads from GL as that character. -/
theorem glElem_cells {r : Nat} {e : Entry} {cells : List Nat}
    (ha : e.assigned cells = true) (hs : e.kind.cellShape cells = true) :
    ∃ b cs, cells = b :: cs ∧ inRange 0x20 0x7F b = true ∧
      ∀ tail, glElem T r e b (cs ++ tail) = some (.graphic r cells, tail) := by
  cases hk : e.kind <;> rw [hk] at hs <;>
    rcases cells with _ | ⟨b, _ | ⟨b2, _ | ⟨b3, l⟩⟩⟩ <;>
    simp only [Kind.cellShape, Bool.false_eq_true, Bool.and_eq_true] at hs
  · have hb := inRange_iff.1 hs
    refine ⟨b, [], rfl, inRange_iff.2 (by omega), fun tail => ?_⟩
    have h1 : (b == 0x20) = false := beq_eq_false_iff_ne.2 (by omega)
    have h2 : (b == 0x7F) = false := beq_eq_false_iff_ne.2 (by omega)
    simp [glElem, hk, h1, h2, ha]
  · have hb := inRange_iff.1 hs
    refine ⟨b, [], rfl, hs, fun tail => ?_⟩
    simp [glElem, hk, ha]
  · have hb := inRange_iff.1 hs.1
    refine ⟨b, [b2], rfl, inRange_iff.2 (by omega), fun tail => ?_⟩
    have h1 : (b == 0x20) = false := beq_eq_false_iff_ne.2 (by omega)
    have h2 : (b == 0x7F) = false := beq_eq_false_iff_ne.2 (by omega)
    simp [glElem, hk, h1, h2, ha]

theorem takeWhile_append_stop {p : Nat → Bool} {rest : List Nat}
    (hr : ∀ x, rest.head? = some x → p x = false) :
    ∀ l : List Nat, l.all p = true → (l ++ rest).takeWhile p = l
  | [], _ => by
    cases rest with
    | nil => rfl
    | cons x xs => simp [hr x rfl]
  | a :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [h.1, takeWhile_append_stop hr l h.2]

/-- A control sequence with bytes in their columns reads back after CSI. -/
theorem csiElem_append (r : Nat) {ps is : List Nat} {f : Nat}
    (hps : ps.all (csiByte 0x30 0x3F) = true) (his : is.all (csiByte 0x20 0x2F) = true)
    (hf : csiByte 0x40 0x7E f = true) (hcsi : T.csi ps is f = true) (tail : List Nat) :
    csiElem T r (ps ++ (is ++ f :: tail)) = some (.controlSequence r ps is f, tail) := by
  have disjoint {a b c d x : Nat} (h : csiByte a b x = true)
      (hd : b < c ∨ d < a) : csiByte c d x = false := by
    apply Bool.eq_false_iff.2
    intro hn
    simp only [csiByte, inRange, Bool.and_eq_true, decide_eq_true_eq] at h hn
    omega
  have h2 : (is ++ f :: tail).takeWhile (csiByte 0x20 0x2F) = is :=
    takeWhile_append_stop (fun x hx => by
      simp only [List.head?_cons, Option.some.injEq] at hx
      subst x
      exact disjoint hf (by omega)) is his
  have h1 : (ps ++ (is ++ f :: tail)).takeWhile (csiByte 0x30 0x3F) = ps :=
    takeWhile_append_stop (fun x hx => by
      cases is with
      | nil =>
        simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hx
        subst x
        exact disjoint hf (by omega)
      | cons a is' =>
        simp only [List.cons_append, List.head?_cons, Option.some.injEq, List.all_cons,
          Bool.and_eq_true] at hx his
        subst x
        exact disjoint his.1 (by omega)) ps hps
  simp [csiElem, h1, h2, hf, hcsi]

/-- Invoking an element reads as that shift: the state after has the
element in GL and is otherwise the same. -/
theorem read_invoke {st st' : State} {i : Nat} {pre : List Nat}
    (hi : st.invoke reg i = some (pre, st')) :
    st' = { st with gl := i } ∧ ∃ k, k ≤ pre.length ∧ ∀ f tail,
      read reg T area (f + k) st (pre ++ tail) = read reg T area f st' tail := by
  unfold State.invoke at hi
  split at hi
  · next hgl =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    have : st.gl = i := by simpa using hgl
    subst this
    exact ⟨rfl, 0, Nat.le_refl _, fun f tail => rfl⟩
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hi
    obtain ⟨b, hb, rfl, rfl⟩ := hi
    have hp := List.find?_some hb
    simp only [beq_iff_eq, Option.map_eq_some_iff] at hp
    obtain ⟨⟨r, fn⟩, hfn, rfl⟩ := hp
    exact ⟨rfl, 1, Nat.le_refl _, fun f tail => read_lockingShift hfn f tail⟩

/-- Putting a control set in place reads as its designation, and leaves it
designated. -/
theorem read_controlSet (h : reg.Sound) {st st' : State} {r : Nat} {e : Entry}
    {pre : List Nat} (he : reg.entry? r = some e) (hc : controlSet reg T st r = some (pre, st')) :
    st'.control? e.kind = some r ∧ ∃ k, k ≤ pre.length ∧ ∀ f tail,
      read reg T area (f + k) st (pre ++ tail) = read reg T area f st' tail := by
  unfold controlSet at hc
  rw [he] at hc
  simp only at hc
  split at hc
  · cases hc
  · next hg =>
    split at hc
    · next hd =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨by simpa using hd, 0, Nat.le_refl _, fun f tail => rfl⟩
    · split at hc
      · next d hl =>
        split at hc
        · next hk =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hc
          obtain ⟨rfl, rfl⟩ := hc
          obtain ⟨hmem, hent, hdef⟩ := Register.lowest?_spec hl
          have hk' : d.kind = e.kind := by simpa using hk
          refine ⟨?_, 1, by simp, fun f tail => ?_⟩
          · rw [← hk']
            rw [← hk'] at hg
            cases hd : d.kind <;> simp [hd, Kind.isGraphic] at hg <;>
              simp [State.designate, State.control?]
          · have := read_esc (area := area)
              (fun tail => Register.designation?_append h.prefixFree hmem (hent ▸ hdef) tail)
              f st tail
            rw [hent] at this
            simpa using this
        · cases hc
      · cases hc

/-- A graphic character of the set in GL reads back. -/
theorem read_cells (h : reg.Sound) {st : State} {r : Nat} {e : Entry} {cells : List Nat}
    (he : reg.entry? r = some e) (hg : e.kind.isGraphic = true)
    (ha : e.assigned cells = true) (hst : st.g st.gl = some r) :
    1 ≤ cells.length ∧ ∀ f tail, read reg T area (f + 1) st (cells ++ tail) =
      (read reg T area f st tail).map (.graphic r cells :: ·) := by
  obtain ⟨b, cs, rfl, hb, hx⟩ := glElem_cells (T := T) (r := r) ha (h.cells r e he cells ha)
  have hs : st.set? reg st.gl = some (r, e) := by simp [State.set?, hst, he, hg]
  exact ⟨by simp, fun f tail => read_gl hb hs (hx tail) f⟩

/-- SPACE or DELETE reads back. -/
theorem read_spaceDelete {st st' : State} {b : Nat} {x : Elem} {out : List Nat}
    (hb : inRange 0x20 0x7F b = true)
    (hx : ∀ r e rest, (e.kind != Kind.g96) = true → glElem T r e b rest = some (x, rest))
    (hs : spaceDelete reg st b = some (out, st')) :
    ∃ k, k ≤ out.length ∧ ∀ f tail,
      read reg T area (f + k) st (out ++ tail) = (read reg T area f st' tail).map (x :: ·) := by
  unfold spaceDelete at hs
  split at hs
  · next r e hset =>
    split at hs
    · next hk =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact ⟨1, Nat.le_refl _, fun f tail => read_gl hb hset (hx r e tail hk) f⟩
    · split at hs
      · next r0 e0 hset0 =>
        split at hs
        · next hk0 =>
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hs
          obtain ⟨⟨pre, st1⟩, hinv, rfl, rfl⟩ := hs
          obtain ⟨hst1, k, hk, hread⟩ := read_invoke (T := T) (area := area) hinv
          have hset1 : st1.set? reg st1.gl = some (r0, e0) := by
            rw [hst1]
            exact hset0
          dsimp only
          refine ⟨k + 1, by simp; omega, fun f tail => ?_⟩
          have e : f + (k + 1) = f + 1 + k := by omega
          rw [List.append_assoc, e, hread]
          exact read_gl hb hset1 (hx r0 e0 tail hk0) f
        · cases hs
      · cases hs
  · cases hs

/-- One element of the DER coding reads back as that element. -/
theorem read_derStep (h : reg.Sound) {st st' : State} {x : Elem} {out : List Nat}
    (hok : T.elemOk reg x = true) (hs : derStep reg T st x = some (out, st')) :
    ∃ k, k ≤ out.length ∧ ∀ f tail,
      read reg T area (f + k) st (out ++ tail) = (read reg T area f st' tail).map (x :: ·) := by
  cases x with
  | space =>
    exact read_spaceDelete (by decide) (fun r e rest hk => by simp [glElem, hk]) hs
  | delete =>
    have hd : T.delete = true := hok
    simp only [derStep, hd, ite_true] at hs
    exact read_spaceDelete (by decide) (fun r e rest hk => by simp [glElem, hk, hd]) hs
  | graphic r cells =>
    simp only [StringType.elemOk] at hok
    split at hok
    · next e he =>
      simp only [Bool.and_eq_true] at hok
      obtain ⟨⟨hg, hdef⟩, ha⟩ := hok
      simp only [derStep] at hs
      split at hs
      · next i hfind =>
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hs
        obtain ⟨⟨pre, st1⟩, hinv, rfl, rfl⟩ := hs
        obtain ⟨hst1, k, hk, hread⟩ := read_invoke (T := T) (area := area) hinv
        have hgi : st.g i = some r := by
          have := List.find?_some hfind
          simpa using this
        obtain ⟨hlen, hcells⟩ :=
          read_cells (T := T) (area := area) (st := st1) h he hg ha (by rw [hst1]; exact hgi)
        dsimp only
        refine ⟨k + 1, by simp; omega, fun f tail => ?_⟩
        have e : f + (k + 1) = f + 1 + k := by omega
        rw [List.append_assoc, e, hread]
        exact hcells f tail
      · split at hs
        · next d hl =>
          split at hs
          · next hdk =>
            simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hs
            obtain ⟨⟨pre, st1⟩, hinv, rfl, rfl⟩ := hs
            obtain ⟨hst1, k, hk, hread⟩ := read_invoke (T := T) (area := area) hinv
            obtain ⟨hmem, hent, hdef'⟩ := Register.lowest?_spec hl
            have hgi : (st.designate d.kind d.element r).g d.element = some r := by
              cases hd : d.kind <;> simp [hd, Kind.isGraphic] at hdk <;> simp [State.designate, State.g]
            obtain ⟨hlen, hcells⟩ :=
              read_cells (T := T) (area := area) (st := st1) h he hg ha (by rw [hst1]; exact hgi)
            dsimp only
            refine ⟨k + 2, by simp; omega, fun f tail => ?_⟩
            have hesc := read_esc (area := area)
              (fun tail => Register.designation?_append h.prefixFree hmem (hent ▸ hdef') tail)
              (f + k + 1) st (pre ++ (cells ++ tail))
            rw [hent] at hesc
            have e1 : (0x1B :: d.octets ++ pre ++ cells) ++ tail =
                0x1B :: (d.octets ++ (pre ++ (cells ++ tail))) := by simp
            have e2 : f + (k + 2) = f + k + 1 + 1 := by omega
            have e3 : f + k + 1 = f + 1 + k := by omega
            rw [e1, e2, hesc, e3, hread]
            exact hcells f tail
          · cases hs
        · cases hs
    · cases hok
  | control r b =>
    simp only [StringType.elemOk] at hok
    split at hok
    · next e he =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨hdef, hcell⟩, hfn⟩ := hok
      simp only [derStep, Option.map_eq_some_iff, Prod.mk.injEq] at hs
      obtain ⟨⟨pre, st1⟩, hcs, rfl, rfl⟩ := hs
      obtain ⟨hst1, k, hk, hread⟩ := read_controlSet (T := T) (area := area) h he hcs
      have hfun : st1.function reg b = some (r, .character) := by
        rw [State.function_of_control he hcell hst1, hfn]
        rfl
      dsimp only
      refine ⟨k + 1, by simp; omega, fun f tail => ?_⟩
      have e : f + (k + 1) = f + 1 + k := by omega
      rw [List.append_assoc, e, hread]
      exact read_character hfun f tail
    · cases hok
  | controlSequence r ps is fb =>
    simp only [StringType.elemOk] at hok
    split at hok
    · next e he =>
      simp only [Bool.and_eq_true] at hok
      obtain ⟨⟨⟨⟨⟨hdef, hng⟩, hps⟩, his⟩, hf⟩, hcsi⟩ := hok
      simp only [derStep] at hs
      split at hs
      · next pre st1 hcs =>
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hs
        obtain ⟨b, hb, rfl, rfl⟩ := hs
        obtain ⟨hst1, k, hk, hread⟩ := read_controlSet (T := T) (area := area) h he hcs
        have hfun : st1.function reg b = some (r, .csi) := by
          have := List.find?_some hb
          simpa using this
        refine ⟨k + 1, by simp; omega, fun f tail => ?_⟩
        have e1 : (pre ++ b :: ps ++ is ++ [fb]) ++ tail =
            pre ++ (b :: (ps ++ (is ++ fb :: tail))) := by simp
        have e : f + (k + 1) = f + 1 + k := by omega
        rw [e1, e, hread]
        exact read_csi hfun (csiElem_append r hps his hf hcsi tail) f
      · cases hs
    · cases hok

/-- The DER coding of a value of the type reads back as that value, from any
state, with either single-shift area, over any sound register. -/
theorem read_derCoding (h : reg.Sound) :
    ∀ (es : List Elem) (st : State) (c : List Nat), (∀ x ∈ es, T.elemOk reg x = true) →
      derCoding reg T st es = some c → ∀ fuel, c.length < fuel →
      read reg T area fuel st c = some es
  | [], st, c, _, hc, fuel, _ => by
    simp only [derCoding, Option.some.injEq] at hc
    subst hc
    exact read_nil fuel st
  | x :: es, st, c, hok, hc, fuel, hfuel => by
    simp only [derCoding] at hc
    split at hc
    · cases hc
    · next out st' hstep =>
      simp only [Option.map_eq_some_iff] at hc
      obtain ⟨c', hc', rfl⟩ := hc
      obtain ⟨k, hk, hread⟩ :=
        read_derStep (area := area) h (hok x (List.mem_cons_self ..)) hstep
      have hlen : (out ++ c').length = out.length + c'.length := List.length_append
      have e : fuel = (fuel - k) + k := by omega
      rw [e, hread, read_derCoding h es st' c' (fun y hy => hok y (List.mem_cons_of_mem _ hy)) hc'
        (fuel - k) (by omega)]
      rfl

end

/-! ## The entries held are sound, and TeletexString -/

theorem Register.mem_of_entry? {reg : Register} {n : Nat} {e : Entry}
    (h : reg.entry? n = some e) : (n, e) ∈ reg := by
  simp only [Register.entry?, Option.map_eq_some_iff] at h
  obtain ⟨⟨n', e'⟩, hf, rfl⟩ := h
  have hn := List.find?_some hf
  simp only [beq_iff_eq] at hn
  subst hn
  exact List.mem_of_find?_eq_some hf

/-- Every cell of an entry held lies where a set of its kind has cells. -/
theorem cellAssigned_shape (n : Nat) (cs : List Nat) (h : cellAssigned n cs = true) :
    (n = 6 ∨ n = 102 ∨ n = 103 ∨ n = 150 → Kind.cellShape .g94 cs = true) ∧
    (n = 126 ∨ n = 144 ∨ n = 153 ∨ n = 156 ∨ n = 164 → Kind.cellShape .g96 cs = true) ∧
    (n = 87 ∨ n = 165 ∨ n = 168 → Kind.cellShape .g94x94 cs = true) := by
  unfold cellAssigned at h
  split at h <;>
    simp only [Kind.cellShape, cell94x94, inRange, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, beq_iff_eq, Bool.false_eq_true] at h ⊢ <;>
    refine ⟨fun hn => ?_, fun hn => ?_, fun hn => ?_⟩ <;>
    omega

/-- The entries held are a sound register. -/
theorem held_sound : held.Sound where
  prefixFree := by decide +kernel
  cells := by
    intro n e he cs ha
    have hmem := Register.mem_of_entry? he
    simp only [held, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      obtain ⟨rfl, rfl⟩ := h <;>
      first
        | cases ha
        | exact (cellAssigned_shape _ cs ha).1 (by decide)
        | exact (cellAssigned_shape _ cs ha).2.1 (by decide)
        | exact (cellAssigned_shape _ cs ha).2.2 (by decide)

/-- X.690 11.4 with 8.23.5: the DER coding of a TeletexString value reads
back as that value. -/
theorem teletex_der_reads {es : List Elem} {c : List Nat}
    (hes : ∀ x ∈ es, teletex.elemOk held x = true)
    (hc : derCoding held teletex teletex.initial es = some c) :
    teletex.reads held .gl c = some es :=
  read_derCoding held_sound es teletex.initial c hes hc (c.length + 1) (Nat.lt_succ_self _)

/-! ## Deciding contents -/

instance (reg : Register) (T : StringType) (c : List Nat) (es : List Elem) :
    Decidable (Ber reg T c es) := by unfold Ber; infer_instance

instance (reg : Register) (T : StringType) (c : List Nat) (es : List Elem) :
    Decidable (Der reg T c es) := by unfold Der; infer_instance

/-- Contents `c` are a coding of some value under the basic encoding rules. -/
def IsBer (reg : Register) (T : StringType) (c : List Nat) : Prop := ∃ es, Ber reg T c es

/-- Contents `c` are the coding of some value under the distinguished
encoding rules. -/
def IsDer (reg : Register) (T : StringType) (c : List Nat) : Prop := ∃ es, Der reg T c es

/-- The check for `IsBer`: the octets read, with one of the single-shift
areas, as characters that meet the combination rules. -/
def isBer (reg : Register) (T : StringType) (c : List Nat) : Bool :=
  [SsArea.gl, SsArea.gr].any fun area =>
    match T.reads reg area c with
    | some es => combining es
    | none => false

/-- The check for `IsDer`: the octets read, the characters meet the
combination rules, and their DER coding is these octets. -/
def isDer (reg : Register) (T : StringType) (c : List Nat) : Bool :=
  match T.reads reg .gl c with
  | some es => combining es && derCoding reg T T.initial es == some c
  | none => false

theorem isBer_iff (reg : Register) (T : StringType) (c : List Nat) :
    isBer reg T c = true ↔ IsBer reg T c := by
  simp only [isBer, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, IsBer, Ber]
  constructor
  · rintro (h | h)
    · split at h
      · next es he => exact ⟨es, .inl he, h⟩
      · cases h
    · split at h
      · next es he => exact ⟨es, .inr he, h⟩
      · cases h
  · rintro ⟨es, he | he, hcomb⟩
    · exact .inl (by rw [he]; exact hcomb)
    · exact .inr (by rw [he]; exact hcomb)

theorem isDer_iff (reg : Register) (T : StringType) (c : List Nat) :
    isDer reg T c = true ↔ IsDer reg T c := by
  simp only [isDer, IsDer, Der]
  constructor
  · intro h
    split at h
    · next es he =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨es, he, h.1, h.2⟩
    · cases h
  · rintro ⟨es, he, hcomb, hder⟩
    rw [he]
    simp [hcomb, hder]

/-- Whether octets are contents of a string type is decidable, under either
set of encoding rules. -/
instance (reg : Register) (T : StringType) (c : List Nat) : Decidable (IsBer reg T c) :=
  decidable_of_iff _ (isBer_iff reg T c)

instance (reg : Register) (T : StringType) (c : List Nat) : Decidable (IsDer reg T c) :=
  decidable_of_iff _ (isDer_iff reg T c)

/-- What the distinguished encoding rules accept, the basic ones accept. -/
theorem Der.ber {reg : Register} {T : StringType} {c : List Nat} {es : List Elem}
    (h : Der reg T c es) : Ber reg T c es :=
  ⟨.inl h.1, h.2.1⟩

/-! ## What X.690 7.4 fixes for a string, and what no clause fixes

X.690 7.4: "No alternative encodings are permitted by the Canonical
Encoding Rules or Distinguished Encoding Rules." For the code extension
X.690 11.4 says which of the alternatives stays, and `derCoding` is that
one. For the parameter string of a control function no clause does:

* X.690 clause 11 restricts designation and invocation (11.4) and nothing
  else of a register-defined string; 8.23.5 refers the octets to ISO/IEC
  2022 and the registrations.
* ECMA-48 5.4.2 e), f) and h) each say what "may be omitted"; 2.2 b) asks
  only for "the coded representation that is specified in this Standard for
  that control function", and every spelling of 5.4.2 is one.
* T.61 4.2.3.1 c), in its note, forbids leading zeros
  (`teletexCsiSyntax`). It does not choose between a default written out
  and one left out: 3.3.3.4 has both for SHS, 4.2.4.2 gives the coding as
  "CSI P1 . . . Pn 2/0 4/11", and Annex D (for information) says the
  parameter bytes "may be omitted if the default parameter value is to
  apply".
* X.680 3.8.2, 39, 41 and 51.5.4 say what the value is and how it is
  counted, not how it is coded.

So this module does not choose a spelling. `Der` takes every spelling the
type allows, and what holds is:

* one list of elements has one DER coding (`Der.coding_unique`), and one
  coding codes one list of elements (`Der.value_unique`);
* two DER codings of the same string of characters are equal exactly when
  the control sequences in them are spelled alike (`Der.coding_eq_iff`);
* a string without control sequences has one DER coding
  (`Der.unique_of_plain`);
* the spelling changes only the parameter bytes: the designations and
  shifts of the coding, and whether there is a coding at all, are the same
  for every spelling (`derStep_same`, `derCoding_same`);
* a character string with a control function that has two spellings has
  two DER codings (`teletex_shs_spellings`), so for such a value the
  encoder of X.690 7.4 is not unique. -/

/-- One list of elements has one DER coding. -/
theorem Der.coding_unique {reg : Register} {T : StringType} {c c' : List Nat} {es : List Elem}
    (h : Der reg T c es) (h' : Der reg T c' es) : c = c' :=
  Option.some.inj (h.2.2.symm.trans h'.2.2)

/-- One coding codes one list of elements. -/
theorem Der.value_unique {reg : Register} {T : StringType} {c : List Nat} {es es' : List Elem}
    (h : Der reg T c es) (h' : Der reg T c es') : es = es' :=
  Option.some.inj (h.1.symm.trans h'.1)

/-- Two DER codings are the same octets exactly when they code the same
list of elements, control sequences spelled alike. -/
theorem Der.coding_eq_iff {reg : Register} {T : StringType} {c c' : List Nat} {a b : List Elem}
    (h : Der reg T c a) (h' : Der reg T c' b) : c = c' ↔ a = b :=
  ⟨by rintro rfl; exact h.value_unique h', by rintro rfl; exact h.coding_unique h'⟩

/-- A string of characters without control sequences has one DER coding. -/
theorem Der.unique_of_plain {reg : Register} {T : StringType} {c c' : List Nat}
    {a b : List Elem} (h : Der reg T c a) (h' : Der reg T c' b) (hs : SameString a b)
    (hp : ∀ x ∈ a, x.isControlSequence = false) : c = c' := by
  have := hs.eq_of_plain hp
  subst this
  exact h.coding_unique h'

/-- The code state after an element does not depend on how a control
sequence is spelled, nor does whether the element can be coded. -/
theorem derStep_same (reg : Register) (T : StringType) (st : State) {x y : Elem}
    (h : x.Same y) :
    (derStep reg T st x).map (·.2) = (derStep reg T st y).map (·.2) := by
  cases x with
  | controlSequence r ps is f =>
    cases y with
    | controlSequence r' ps' is' f' =>
      simp only [Elem.Same, Elem.character, Character.function.injEq] at h
      obtain ⟨rfl, _, _, _⟩ := h
      simp only [derStep]
      cases controlSet reg T st r with
      | none => rfl
      | some p =>
        obtain ⟨pre, st'⟩ := p
        dsimp only
        cases st'.octet? reg (r, .csi) <;> rfl
    | _ => simp [Elem.Same, Elem.character] at h
  | _ =>
    have := h.eq_of_plain rfl
    subst this
    rfl

/-- Two spellings of one string of characters both have a DER coding, or
neither has. -/
theorem derCoding_same (reg : Register) (T : StringType) :
    ∀ (a b : List Elem) (st : State), SameString a b →
      (derCoding reg T st a).isSome = (derCoding reg T st b).isSome
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [SameString] at h
  | _ :: _, [], _, h => by simp [SameString] at h
  | x :: a, y :: b, st, h => by
    simp only [SameString, List.map_cons, List.cons.injEq] at h
    have hs := derStep_same reg T st (x := x) (y := y) h.1
    simp only [derCoding]
    cases hx : derStep reg T st x with
    | none =>
      cases hy : derStep reg T st y with
      | none => rfl
      | some q => simp [hx, hy] at hs
    | some p =>
      cases hy : derStep reg T st y with
      | none => simp [hx, hy] at hs
      | some q =>
        obtain ⟨o1, s1⟩ := p
        obtain ⟨o2, s2⟩ := q
        simp only [hx, hy, Option.map_some, Option.some.injEq] at hs
        subst hs
        simp only [Option.isSome_map]
        exact derCoding_same reg T a b s1 h.2

/-- T.61 3.3.3.4: "all terminals must be able to receive text containing
SHS with parameter value "0" and SHS without a parameter value." SHS is CSI
Ps 2/0 4/11 (4.2.4.2), and CSI is 9/11 of registration 107. Both spellings
are DER contents of a TeletexString, of one character each, and the two
values are the same string of characters. So this value has two DER
codings. -/
theorem teletex_shs_spellings :
    let omitted := [Elem.controlSequence 107 [] [0x20] 0x4B]
    let written := [Elem.controlSequence 107 [0x30] [0x20] 0x4B]
    Der held teletex [0x9B, 0x20, 0x4B] omitted ∧
      Der held teletex [0x9B, 0x30, 0x20, 0x4B] written ∧
      SameString omitted written ∧ omitted ≠ written ∧
      omitted.length = 1 ∧ written.length = 1 := by
  decide +kernel

/-! ## Examples -/

/-- T.61 E.3.2.2 permits combined underlining and italics, but its note 5
forbids combining the default rendition with another parameter value.
An omitted field is also the default. -/
example :
    IsDer held teletex [0x9B, 0x33, 0x3B, 0x34, 0x6D] ∧
    IsDer held teletex [0x9B, 0x30, 0x6D] ∧
    ¬ IsBer held teletex [0x9B, 0x30, 0x3B, 0x34, 0x6D] ∧
    ¬ IsBer held teletex [0x9B, 0x34, 0x3B, 0x30, 0x6D] ∧
    ¬ IsBer held teletex [0x9B, 0x3B, 0x34, 0x6D] := by
  decide +kernel

/-- ECMA-48 clause 9 gives the high-bit bytes the same meanings in a
GeneralString control sequence. T.61's column restrictions still reject
them in TeletexString. -/
example :
    let low := [0x1B, 0x22, 0x48, 0x9B, 0x30, 0x20, 0x4B]
    let high := [0x1B, 0x22, 0x48, 0x9B, 0xB0, 0xA0, 0xCB]
    IsBer held general low ∧ IsBer held general high ∧
      SameString [Elem.controlSequence 107 [0x30] [0x20] 0x4B]
        [Elem.controlSequence 107 [0xB0] [0xA0] 0xCB] ∧
      ¬ IsBer held teletex [0x9B, 0xB0, 0xA0, 0xCB] ∧
      ¬ IsBer held general [0x1B, 0x22, 0x48, 0x9B, 0x130, 0x20, 0x4B] := by
  decide +kernel

/-- SHS with another parameter value (1) is another character, and SHS with
a leading zero is not Teletex coding (T.61 4.2.3.1 c), note). -/
example : ¬ SameString [Elem.controlSequence 107 [] [0x20] 0x4B]
      [Elem.controlSequence 107 [0x31] [0x20] 0x4B] ∧
    IsDer held teletex [0x9B, 0x31, 0x20, 0x4B] ∧
    ¬ IsBer held teletex [0x9B, 0x30, 0x30, 0x20, 0x4B] := by decide +kernel

/-- "Jones" as its ISO 646 octets (the value of the EXAMPLE of X.690 8.23). -/
def jones : List Nat := [0x4A, 0x6F, 0x6E, 0x65, 0x73]

/-- The assumed escape sequences of X.690 Table 3 for TeletexString, written
out: ESC 2/8 7/5 LS0, ESC 2/1 4/5, ESC 2/2 4/8. -/
def teletexAssumed : List Nat := [0x1B, 0x28, 0x75, 0x0F, 0x1B, 0x21, 0x45, 0x1B, 0x22, 0x48]

/-- X.690 8.23.5.2, 8.23.5.3: a TeletexString that starts with its assumed
escape sequences codes the same value as one without them, under the basic
encoding rules. X.690 11.4: only the one without them is DER, since every
one of them designates an entry that is designated already. -/
example :
    let v := jones.map fun b => Elem.graphic 102 [b]
    Ber held teletex jones v ∧ Ber held teletex (teletexAssumed ++ jones) v ∧
      Der held teletex jones v ∧ ¬ IsDer held teletex (teletexAssumed ++ jones) := by
  decide +kernel

/-- A designation of the entry already designated (102 as G0 again) reads
under the basic encoding rules and is not DER. -/
example : IsBer held teletex [0x1B, 0x28, 0x75, 0x41] ∧
    ¬ IsDer held teletex [0x1B, 0x28, 0x75, 0x41] := by decide +kernel

/-- Entry 103 has an escape sequence for G0. Designating it as G0 is DER;
designating it as G1 and invoking it with LS1, or as G2 and taking the
character with SS2, reads under the basic encoding rules and is not DER
(X.690 11.4: "into the smallest numbered G or C set"). -/
example : IsDer held teletex [0x1B, 0x28, 0x76, 0x21] ∧
    IsBer held teletex [0x1B, 0x29, 0x76, 0x0E, 0x21] ∧
    ¬ IsDer held teletex [0x1B, 0x29, 0x76, 0x0E, 0x21] ∧
    IsBer held teletex [0x1B, 0x2A, 0x76, 0x19, 0x21] ∧
    ¬ IsDer held teletex [0x1B, 0x2A, 0x76, 0x19, 0x21] := by decide +kernel

/-- A shift that invokes what is in GL already, and a designation after the
last character, read under the basic encoding rules and are not DER
(X.690 7.4). -/
example : IsBer held teletex [0x0F, 0x41] ∧ ¬ IsDer held teletex [0x0F, 0x41] ∧
    IsBer held teletex [0x41, 0x1B, 0x2D, 0x52] ∧
    ¬ IsDer held teletex [0x41, 0x1B, 0x2D, 0x52] := by decide +kernel

/-- The assumed escape sequences of X.690 Table 3 for GeneralString, ESC 2/8
4/2 LS0 and ESC 2/1 4/0, read under the basic encoding rules and are not
DER. -/
example : IsBer held general ([0x1B, 0x28, 0x42, 0x0F, 0x1B, 0x21, 0x40] ++ jones) ∧
    ¬ IsDer held general ([0x1B, 0x28, 0x42, 0x0F, 0x1B, 0x21, 0x40] ++ jones) ∧
    IsDer held general jones := by decide +kernel

/-- GraphicString has no DELETE and no control set (X.680 Table 8, X.690
Table 3); GeneralString has both. -/
example : ¬ IsBer held graphic [0x41, 0x7F] ∧ ¬ IsBer held graphic [0x41, 0x0A] ∧
    IsDer held general [0x41, 0x7F] ∧ IsDer held general [0x41, 0x0A] := by decide +kernel

/-- A cell that the code table of its entry marks as not to be used is not
a character: 5/12 of entry 102. With entry 6 designated, the cell is
REVERSE SOLIDUS. -/
example : ¬ IsBer held teletex [0x5C] ∧ IsDer held teletex [0x1B, 0x28, 0x42, 0x5C] := by
  decide +kernel

/-- ISO-IR 103 note 3: a diacritical mark is followed by the letter it
combines with. Acute accent 4/2 with `e` is a value; with `b`, or last in
the string, it is not. -/
example : IsDer held teletex [0x1B, 0x28, 0x76, 0x42, 0x1B, 0x28, 0x75, 0x65] ∧
    ¬ IsBer held teletex [0x1B, 0x28, 0x76, 0x42, 0x1B, 0x28, 0x75, 0x62] ∧
    ¬ IsBer held teletex [0x1B, 0x28, 0x76, 0x42] := by decide +kernel

/-- ECMA-48 clause 9 permits high-bit CSI aliases that Teletex coding
excludes. -/
example : teletexCsiSyntax [0xB0] [0xA0] 0xCB = false ∧
    csiSyntax [0xB0] [0xA0] 0xCB = true := by decide

/-- T.61 excludes a leading zero even when the parameter value is valid. -/
example : teletexCsiSyntax [0x30, 0x30] [0x20] 0x4B = false ∧
    csiSyntax [0x30, 0x30] [0x20] 0x4B = true := by decide

end Charsets.Iso2022
