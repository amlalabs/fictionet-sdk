import X509ProtoSpec

/-!
# Textual encodings of PKIX structures (RFC 7468, "PEM")

The textual encoding of RFC 7468: encapsulation boundaries with a label,
the base64 of RFC 4648 section 4 between them, the three grammars of RFC
7468 section 3 (standard, lax and strict), the labels of sections 5 to 13,
and what generators and parsers must do.

| RFC section | Rule | Definition |
| --- | --- | --- |
| RFC 7468 2, 3 | Encapsulation boundaries are "-----BEGIN " label "-----" and "-----END " label "-----"; the label grammar | `preeb`, `posteb`, `LabelChar`, `Label` |
| RFC 7468 2, 3 | Whitespace, blanks and line ends (CRLF, CR, LF) | `Wsp`, `W`, `Eol` |
| RFC 4648 4, 3.2, 3.5 | base64: the alphabet, 24-bit groups, "=" padding, pad bits zero for encoders; decoders may reject nonzero pad bits | `base64Symbol`, `Base64Char`, `base64EncodeWith`, `base64Encode`, `Base64Decodes` |
| RFC 7468 3 Figure 1 | The standard grammar | `Base64Line`, `Base64Finl`, `Base64Text`, `StandardText` |
| RFC 7468 3 Figure 2 | The lax grammar | `LaxBase64Text`, `LaxText` |
| RFC 7468 3 Figure 3 | The strict grammar | `StrictBase64Text`, `StrictText` |
| RFC 7468 2 | Generators put the same label on both boundaries, wrap the base64 at 64 characters, emit no extraneous whitespace; new implementations SHOULD emit the strict format | `GeneratorOk`, `GeneratorRecommended` |
| RFC 7468 2, 3 | Parsers: one of the three grammars by context; any newline convention; MAY disregard a mismatched END label; data before the boundaries and explanatory text after them do not stop a parser; SHOULD ignore non-base64 characters | `Grammar`, `ParserChoices`, `Parses`, `ParsesWithin`, `ToleratesNonBase64` |
| RFC 7468 4 to 13 | Labels: CERTIFICATE, X509 CRL, CERTIFICATE REQUEST, PKCS7, CMS, PRIVATE KEY, ENCRYPTED PRIVATE KEY, ATTRIBUTE CERTIFICATE, PUBLIC KEY | `PemType`, `PemType.label` |
| RFC 7468 5.1, 13 | CERTIFICATE data is a Certificate and PUBLIC KEY data a SubjectPublicKeyInfo (DER here) | `PemType.CarriesDer` |
| RFC 7468 5.1, 6, 7, 8 | Generators never use the historical labels; parsers SHOULD NOT treat "X509 CERTIFICATE", "X.509 CERTIFICATE", "CRL" or "CERTIFICATE CHAIN" as the standard ones, and MAY treat "NEW CERTIFICATE REQUEST" as "CERTIFICATE REQUEST" | `historicalLabel`, `GeneratorOk`, `ParserLabel` |

Left out: the BER (not DER) contents RFC 7468 permits for some types, and
the contents of CRLs, certification requests, PKCS #7 and CMS messages,
private keys and attribute certificates, which these specifications do not
define; only their labels are stated. Which grammar a parser uses ("The
choice of parsing strategy depends on the context of use") is the parser's
choice (`Grammar`).
-/

namespace X509Spec.Pem

/- No RFC rule: the US-ASCII octets of a string literal -/
def ascii (s : String) : Bytes := s.toUTF8.toList

/-! ## Characters and lines -/

/- RFC text (verbatim):
RFC 7468 2:
   In this document,
   "whitespace" means any character or series of characters that
   represent horizontal or vertical space in typography.  In US-ASCII,
   whitespace means HT (0x09), VT (0x0B), FF (0x0C), SP (0x20), CR
   (0x0D), and LF (0x0A); "blank" means HT and SP; lines are divided
   with CRLF, CR, or LF.  The common ABNF production WSP is congruent
   with "blank"; a new production W is used for "whitespace".
-/
/-- WSP: a blank, SP or HT. -/
def Wsp (c : UInt8) : Prop := c = 0x20 ∨ c = 0x09

/- RFC text (verbatim):
RFC 7468 3:
   W                = WSP / CR / LF / %x0B / %x0C           ; whitespace
-/
def W (c : UInt8) : Prop := Wsp c ∨ c = 0x0D ∨ c = 0x0A ∨ c = 0x0B ∨ c = 0x0C

/- RFC text (verbatim):
RFC 7468 3:
  eol        = CRLF / CR / LF
-/
def Eol (e : Bytes) : Prop := e = [0x0D, 0x0A] ∨ e = [0x0D] ∨ e = [0x0A]

/- RFC text (verbatim):
RFC 7468 3:
  eolWSP     = WSP / CR / LF                        ; compare with LWSP
-/
def EolWsp (c : UInt8) : Prop := Wsp c ∨ c = 0x0D ∨ c = 0x0A

/-! ## Labels and encapsulation boundaries -/

/- RFC text (verbatim):
RFC 7468 3:
  labelchar  = %x21-2C / %x2E-7E    ; any printable character,
                                    ; except hyphen-minus
-/
abbrev LabelChar (c : UInt8) : Prop :=
  (0x21 ≤ c.toNat ∧ c.toNat ≤ 0x2C) ∨ (0x2E ≤ c.toNat ∧ c.toNat ≤ 0x7E)

/- RFC text (verbatim):
RFC 7468 3:
  label      = [ labelchar *( ["-" / SP] labelchar ) ]       ; empty ok
-/
/-- The repetition `*( ["-" / SP] labelchar )`: each repetition is a
labelchar, or a hyphen-minus or space followed by a labelchar. -/
def labelTail : Bytes → Bool
  | [] => true
  | [c] => decide (LabelChar c)
  | c :: d :: rest =>
    (decide (LabelChar c) && labelTail (d :: rest)) ||
      ((c == 0x2D || c == 0x20) && decide (LabelChar d) && labelTail rest)

/- RFC text (verbatim):
RFC 7468 2:
   Labels are
   formally case-sensitive, uppercase, and comprised of zero or more
   characters; they do not contain consecutive spaces or hyphen-minuses,
   nor do they contain spaces or hyphen-minuses at either end.

RFC 7468 3:
  label      = [ labelchar *( ["-" / SP] labelchar ) ]       ; empty ok
-/
def Label (l : Bytes) : Prop :=
  match l with
  | [] => True
  | c :: rest => LabelChar c ∧ labelTail rest = true

/- No RFC rule: whether a byte string is a label can be computed -/
instance : (l : Bytes) → Decidable (Label l)
  | [] => isTrue trivial
  | c :: rest => inferInstanceAs (Decidable (LabelChar c ∧ labelTail rest = true))

/- RFC text (verbatim):
RFC 7468 2:
   Textual encoding begins with a line comprising "-----BEGIN ", a
   label, and "-----", and ends with a line comprising "-----END ", a
   label, and "-----".

   There is exactly one space character (SP) separating the "BEGIN" or
   "END" from the label.  There are exactly five hyphen-minus (also
   known as dash) characters ("-") on both ends of the encapsulation
   boundaries, no more, no less.

RFC 7468 3:
  preeb      = "-----BEGIN " label "-----" ; unlike [RFC1421] (A)BNF,
                                           ; eol is not required (but
  posteb     = "-----END " label "-----"   ; see [RFC1421], Section 4.4)
-/
def preeb (label : Bytes) : Bytes := ascii "-----BEGIN " ++ label ++ ascii "-----"
def posteb (label : Bytes) : Bytes := ascii "-----END " ++ label ++ ascii "-----"

/-! ## Base64 (RFC 4648 section 4) -/

/- RFC text (verbatim):
RFC 4648 4:
   Each 6-bit group is used as an index into an array of 64 printable
   characters.  The character referenced by the index is placed in the
   output string.

                      Table 1: The Base 64 Alphabet

     Value Encoding  Value Encoding  Value Encoding  Value Encoding
         0 A            17 R            34 i            51 z
         1 B            18 S            35 j            52 0
         2 C            19 T            36 k            53 1
         3 D            20 U            37 l            54 2
         4 E            21 V            38 m            55 3
         5 F            22 W            39 n            56 4
         6 G            23 X            40 o            57 5
         7 H            24 Y            41 p            58 6
         8 I            25 Z            42 q            59 7
         9 J            26 a            43 r            60 8
        10 K            27 b            44 s            61 9
        11 L            28 c            45 t            62 +
        12 M            29 d            46 u            63 /
        13 N            30 e            47 v
        14 O            31 f            48 w         (pad) =
        15 P            32 g            49 x
        16 Q            33 h            50 y
-/
def base64Symbol (v : Nat) : UInt8 :=
  if v < 26 then UInt8.ofNat (65 + v)
  else if v < 52 then UInt8.ofNat (97 + (v - 26))
  else if v < 62 then UInt8.ofNat (48 + (v - 52))
  else if v = 62 then 43
  else 47

/- RFC text (verbatim):
RFC 7468 3:
  base64char = ALPHA / DIGIT / "+" / "/"

RFC 5234 B.1:
         ALPHA          =  %x41-5A / %x61-7A   ; A-Z / a-z

         DIGIT          =  %x30-39
                                ; 0-9
-/
abbrev Base64Char (c : UInt8) : Prop :=
  (0x41 ≤ c.toNat ∧ c.toNat ≤ 0x5A) ∨ (0x61 ≤ c.toNat ∧ c.toNat ≤ 0x7A) ∨
    (0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∨ c.toNat = 0x2B ∨ c.toNat = 0x2F

/- No RFC rule: a computable check that every octet of a string is a base64char -/
theorem base64Chars_of_all {l : Bytes} (h : (l.all fun c => decide (Base64Char c)) = true) :
    ∀ c ∈ l, Base64Char c :=
  fun c member => of_decide_eq_true (List.all_eq_true.mp h c member)

/- RFC text (verbatim):
RFC 7468 3:
  base64pad  = "="
-/
def base64Pad : UInt8 := 0x3D

/- RFC text (verbatim):
RFC 4648 4:
   The encoding process represents 24-bit groups of input bits as output
   strings of 4 encoded characters.  Proceeding from left to right, a
   24-bit input group is formed by concatenating 3 8-bit input groups.
   These 24 bits are then treated as 4 concatenated 6-bit groups, each
   of which is translated into a single character in the base 64
   alphabet.

   Special processing is performed if fewer than 24 bits are available
   at the end of the data being encoded.  A full encoding quantum is
   always completed at the end of a quantity.  When fewer than 24 input
   bits are available in an input group, bits with value zero are added
   (on the right) to form an integral number of 6-bit groups.  Padding
   at the end of the data is performed using the '=' character.  Since
   all base 64 input is an integral number of octets, only the following
   cases can arise:

   (1) The final quantum of encoding input is an integral multiple of 24
       bits; here, the final unit of encoded output will be an integral
       multiple of 4 characters with no "=" padding.

   (2) The final quantum of encoding input is exactly 8 bits; here, the
       final unit of encoded output will be two characters followed by
       two "=" padding characters.

   (3) The final quantum of encoding input is exactly 16 bits; here, the
       final unit of encoded output will be three characters followed by
       one "=" padding character.

RFC 4648 3.5:
   For example, if the input is only one octet for a base 64 encoding,
   then all six bits of the first symbol are used, but only the first
   two bits of the next symbol are used.  These pad bits MUST be set to
   zero by conforming encoders, which is described in the descriptions
   on padding below.
-/
/-- The base64 of `data` with `padBits` in the pad bits of the last symbol
(4 of them after one final octet, 2 after two). Conforming encoders use
`padBits = 0` (`base64Encode`). -/
def base64EncodeWith (padBits : Nat) : Bytes → Bytes
  | a :: b :: c :: rest =>
    let n := (a.toNat * 256 + b.toNat) * 256 + c.toNat
    [base64Symbol (n / 2 ^ 18), base64Symbol (n / 2 ^ 12 % 64), base64Symbol (n / 2 ^ 6 % 64),
      base64Symbol (n % 64)] ++ base64EncodeWith padBits rest
  | [a, b] =>
    let n := (a.toNat * 256 + b.toNat) * 4 + padBits
    [base64Symbol (n / 2 ^ 12), base64Symbol (n / 2 ^ 6 % 64), base64Symbol (n % 64), base64Pad]
  | [a] =>
    let n := a.toNat * 16 + padBits
    [base64Symbol (n / 2 ^ 6), base64Symbol (n % 64), base64Pad, base64Pad]
  | [] => []

/- RFC text (verbatim):
RFC 4648 3.2:
   Implementations MUST include appropriate pad characters at the end of
   encoded data unless the specification referring to this document
   explicitly states otherwise.

RFC 4648 3.5:
   These pad bits MUST be set to
   zero by conforming encoders, which is described in the descriptions
   on padding below.
-/
def base64Encode (data : Bytes) : Bytes := base64EncodeWith 0 data

/- RFC text (verbatim):
RFC 4648 3.5:
   In some environments, the alteration is critical and therefore
   decoders MAY chose to reject an encoding if the pad bits have not
   been set to zero.  The specification referring to this may mandate a
   specific behaviour.

RFC 4648 3.3:
   Implementations MUST reject the encoded data if it contains
   characters outside the base alphabet when interpreting base-encoded
   data, unless the specification referring to this document explicitly
   states otherwise.
-/
/-- The base64 characters `body` (the alphabet and "=" only) decode to
`data`: `body` is the encoding of `data`, with pad bits that are zero when
the decoder checks them. -/
def Base64Decodes (checkPadBits : Bool) (body data : Bytes) : Prop :=
  ∃ padBits, padBits < (if data.length % 3 = 1 then 16 else if data.length % 3 = 2 then 4 else 1) ∧
    body = base64EncodeWith padBits data ∧ (checkPadBits = true → padBits = 0)

/-! ## The three grammars of RFC 7468 section 3

Each relates a text to its BEGIN and END labels and to `body`, its base64
characters and pad characters in order, without the whitespace and line
ends between them. -/

/- RFC text (verbatim):
RFC 7468 3:
  base64line = 1*base64char *WSP eol
-/
def Base64Line (line chars : Bytes) : Prop :=
  ∃ blanks eol, line = chars ++ blanks ++ eol ∧ chars ≠ [] ∧ (∀ c ∈ chars, Base64Char c) ∧
    (∀ c ∈ blanks, Wsp c) ∧ Eol eol

/- RFC text (verbatim):
RFC 7468 3:
  base64finl = *base64char (base64pad *WSP eol base64pad /
                            *2base64pad) *WSP eol
                       ; ...AB= <EOL> = <EOL> is not good, but is valid
-/
def Base64Finl (line chars : Bytes) : Prop :=
  ∃ cs blanks eol, (∀ c ∈ cs, Base64Char c) ∧ (∀ c ∈ blanks, Wsp c) ∧ Eol eol ∧
    ((∃ blanks1 eol1, (∀ c ∈ blanks1, Wsp c) ∧ Eol eol1 ∧
        line = cs ++ [base64Pad] ++ blanks1 ++ eol1 ++ [base64Pad] ++ blanks ++ eol ∧
        chars = cs ++ [base64Pad, base64Pad]) ∨
      (∃ pads, pads.length ≤ 2 ∧ (∀ p ∈ pads, p = base64Pad) ∧
        line = cs ++ pads ++ blanks ++ eol ∧ chars = cs ++ pads))

/- RFC text (verbatim):
RFC 7468 3:
  base64text = *base64line base64finl
         ; we could also use <encbinbody> from RFC 1421, which requires
         ; 16 groups of 4 chars, which means exactly 64 chars per
         ; line, except the final line, but this is more accurate
-/
def Base64Text (text body : Bytes) : Prop :=
  ∃ (lines : List (Bytes × Bytes)) (finl finlChars : Bytes),
    (∀ l ∈ lines, Base64Line l.1 l.2) ∧ Base64Finl finl finlChars ∧
    text = (lines.map Prod.fst).flatten ++ finl ∧ body = (lines.map Prod.snd).flatten ++ finlChars

/- RFC text (verbatim):
RFC 7468 3:
  textualmsg = preeb *WSP eol
               *eolWSP
               base64text
               posteb *WSP [eol]

                         Figure 1: ABNF (Standard)
-/
def StandardText (text beginLabel endLabel body : Bytes) : Prop :=
  Label beginLabel ∧ Label endLabel ∧
  ∃ blanks1 eol1 space b64 blanks2 eol2,
    text = preeb beginLabel ++ blanks1 ++ eol1 ++ space ++ b64 ++ posteb endLabel ++ blanks2 ++ eol2 ∧
    (∀ c ∈ blanks1, Wsp c) ∧ Eol eol1 ∧ (∀ c ∈ space, EolWsp c) ∧ Base64Text b64 body ∧
    (∀ c ∈ blanks2, Wsp c) ∧ (eol2 = [] ∨ Eol eol2)

/- RFC text (verbatim):
RFC 7468 3:
   laxbase64text    = *(W / base64char) [base64pad *W [base64pad *W]]
-/
def LaxBase64Text (text body : Bytes) : Prop :=
  ∃ main tail pads, text = main ++ tail ∧ (∀ c ∈ main, W c ∨ Base64Char c) ∧
    body = main.filter (fun c => decide (Base64Char c)) ++ pads ∧
    ((tail = [] ∧ pads = []) ∨
      (∃ w1, (∀ c ∈ w1, W c) ∧ tail = base64Pad :: w1 ∧ pads = [base64Pad]) ∨
      (∃ w1 w2, (∀ c ∈ w1, W c) ∧ (∀ c ∈ w2, W c) ∧
        tail = base64Pad :: w1 ++ base64Pad :: w2 ∧ pads = [base64Pad, base64Pad]))

/- RFC text (verbatim):
RFC 7468 3:
   laxtextualmsg    = *W preeb
                      laxbase64text
                      posteb *W

                           Figure 2: ABNF (Lax)
-/
def LaxText (text beginLabel endLabel body : Bytes) : Prop :=
  Label beginLabel ∧ Label endLabel ∧
  ∃ w1 b64 w2, text = w1 ++ preeb beginLabel ++ b64 ++ posteb endLabel ++ w2 ∧
    (∀ c ∈ w1, W c) ∧ LaxBase64Text b64 body ∧ (∀ c ∈ w2, W c)

/- RFC text (verbatim):
RFC 7468 3:
   strictbase64finl = *15(4base64char) (4base64char / 3base64char
                        base64pad / 2base64char 2base64pad) eol

   base64fullline   = 64base64char eol

   strictbase64text = *base64fullline strictbase64finl
-/
def StrictBase64Text (text body : Bytes) : Prop :=
  ∃ (full : List Bytes) (last : Bytes) (eols : List Bytes) (lastEol : Bytes),
    eols.length = full.length ∧ (∀ e ∈ eols, Eol e) ∧ Eol lastEol ∧
    (∀ l ∈ full, l.length = 64 ∧ ∀ c ∈ l, Base64Char c) ∧
    4 ≤ last.length ∧ last.length ≤ 64 ∧ last.length % 4 = 0 ∧
    (∀ c ∈ last.take (last.length - 2), Base64Char c) ∧
    (let t := last.drop (last.length - 2)
     (∀ c ∈ t, Base64Char c) ∨
       (∃ c, Base64Char c ∧ t = [c, base64Pad]) ∨ t = [base64Pad, base64Pad]) ∧
    text = ((full.zip eols).map fun p => p.1 ++ p.2).flatten ++ last ++ lastEol ∧
    body = full.flatten ++ last

/- RFC text (verbatim):
RFC 7468 3:
   stricttextualmsg = preeb eol
                      strictbase64text
                      posteb eol

                          Figure 3: ABNF (Strict)
-/
def StrictText (text beginLabel endLabel body : Bytes) : Prop :=
  Label beginLabel ∧ Label endLabel ∧
  ∃ eol1 b64 eol2, text = preeb beginLabel ++ eol1 ++ b64 ++ posteb endLabel ++ eol2 ∧
    Eol eol1 ∧ StrictBase64Text b64 body ∧ Eol eol2

/-! ## Generators -/

/- RFC text (verbatim):
RFC 7468 2:
   Generators MUST
   put the same label on the "-----END " line (post-encapsulation
   boundary) as the corresponding "-----BEGIN " line.

   Unlike legacy PEM encoding [RFC1421], OpenPGP ASCII armor, and the
   OpenSSH key file format, textual encoding does *not* define or permit
   headers to be encoded alongside the data.  Empty space can appear
   between the pre-encapsulation boundary and the base64, but generators
   SHOULD NOT emit such any such spacing.

   Generators MUST wrap the base64-encoded lines so that each line
   consists of exactly 64 characters except for the final line, which
   will encode the remainder of the data (within the 64-character line
   boundary), and they MUST NOT emit extraneous whitespace.

RFC 4648 3.2:
   Implementations MUST include appropriate pad characters at the end of
   encoded data unless the specification referring to this document
   explicitly states otherwise.

RFC 4648 3.5:
   These pad bits MUST be set to
   zero by conforming encoders, which is described in the descriptions
   on padding below.
-/
/-- What a generator may emit for `data` under `label`: the standard
grammar with the same label at both ends, the conforming base64 of the data
in lines of exactly 64 characters but the last, each line ended by a line
end and nothing else, and no other whitespace (an optional line end after
the END line is part of the grammar). -/
def GeneratorOk (text label data : Bytes) : Prop :=
  Label label ∧
  ∃ (full : List Bytes) (last : Bytes) (eols : List Bytes) (eol1 lastEol eol2 : Bytes),
    full.flatten ++ last = base64Encode data ∧ (∀ l ∈ full, l.length = 64) ∧
    last.length ≤ 64 ∧ (last = [] → full = []) ∧
    eols.length = full.length ∧ (∀ e ∈ eols, Eol e) ∧ Eol eol1 ∧ Eol lastEol ∧
    (eol2 = [] ∨ Eol eol2) ∧
    text = preeb label ++ eol1 ++ ((full.zip eols).map fun p => p.1 ++ p.2).flatten ++ last ++
      lastEol ++ posteb label ++ eol2

/- RFC text (verbatim):
RFC 7468 3:
   New implementations SHOULD emit the strict format (Figure 3)
   specified above.
-/
/-- What a generator SHOULD emit: the strict format, which also meets
`GeneratorOk`. -/
def GeneratorRecommended (text label data : Bytes) : Prop :=
  GeneratorOk text label data ∧ StrictText text label label (base64Encode data)

/-! ## Parsers -/

/- RFC text (verbatim):
RFC 7468 3:
   New implementations SHOULD emit the strict format (Figure 3)
   specified above.  The choice of parsing strategy depends on the
   context of use.
-/
inductive Grammar where
  | standard | lax | strict
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 7468 2:
   Parsers
   MAY disregard the label in the post-encapsulation boundary instead of
   signaling an error if there is a label mismatch: some extant
   implementations require the labels to match; others do not.

RFC 7468 3:
   The choice of parsing strategy depends on the
   context of use.

RFC 4648 3.5:
   In some environments, the alteration is critical and therefore
   decoders MAY chose to reject an encoding if the pad bits have not
   been set to zero.
-/
/-- The choices RFC 7468 and RFC 4648 leave to a parser. -/
structure ParserChoices where
  grammar : Grammar
  /-- A mismatched END label is disregarded. -/
  disregardEndLabel : Bool
  /-- Nonzero base64 pad bits are rejected. -/
  checkPadBits : Bool
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 7468 2:
   Between these lines, or "encapsulation
   boundaries", are base64-encoded data according to Section 4 of
   [RFC4648].

   Furthermore, parsers SHOULD ignore whitespace and other non-
   base64 characters and MUST handle different newline conventions.

   The type of data encoded is labeled depending on the type label in
   the "-----BEGIN " line (pre-encapsulation boundary).
-/
/-- The text, in the parser's grammar, encodes `data` under `label` (the
BEGIN label): its base64 characters decode to `data`, and the END label is
the same or the parser disregards it. Every grammar accepts the three line
ends (`Eol`). -/
def Parses (p : ParserChoices) (text label data : Bytes) : Prop :=
  ∃ endLabel body,
    (match p.grammar with
     | .standard => StandardText text label endLabel body
     | .lax => LaxText text label endLabel body
     | .strict => StrictText text label endLabel body) ∧
    (endLabel = label ∨ p.disregardEndLabel = true) ∧ Base64Decodes p.checkPadBits body data

/- RFC text (verbatim):
RFC 7468 2:
   Data before the encapsulation boundaries are
   permitted, and parsers MUST NOT malfunction when processing such
   data.

   Files MAY contain multiple textual encoding instances.  This is used,
   for example, when a file contains several certificates.  Whether the
   instances are ordered or unordered depends on the context.

RFC 7468 5.2:
   Many tools are known to emit explanatory text before the BEGIN and
   after the END lines for PKIX certificates, more than any other type.
   If emitted, such text SHOULD be related to the certificate, such as
   providing a textual representation of key data elements in the
   certificate.
-/
/-- A file with data before, between and after its textual encoding
instances holds the instances `found`, in order: each instance is parsed as
`Parses` says, and the data around them is anything. -/
def ParsesWithin (p : ParserChoices) (file : Bytes) (found : List (Bytes × Bytes)) : Prop :=
  ∃ (texts : List Bytes) (gaps : List Bytes) (last : Bytes),
    texts.length = found.length ∧ gaps.length = found.length ∧
    (∀ i (h : i < found.length), ∃ t, texts[i]? = some t ∧ Parses p t found[i].1 found[i].2) ∧
    file = ((gaps.zip texts).map fun g => g.1 ++ g.2).flatten ++ last

/- RFC text (verbatim):
RFC 7468 2:
   Furthermore, parsers SHOULD ignore whitespace and other non-
   base64 characters and MUST handle different newline conventions.

RFC 4648 3.3:
   Such specifications may instead state, as MIME
   does, that characters outside the base encoding alphabet should
   simply be ignored when interpreting data ("be liberal in what you
   accept").
-/
/-- What a parser SHOULD also accept: between the boundaries, whitespace
and other characters outside the base64 alphabet are ignored. -/
def ToleratesNonBase64 (p : ParserChoices) (text label data : Bytes) : Prop :=
  ∃ endLabel between,
    text = preeb label ++ between ++ posteb endLabel ∧
    (endLabel = label ∨ p.disregardEndLabel = true) ∧
    Base64Decodes p.checkPadBits
      (between.filter fun c => decide (Base64Char c) || c == base64Pad) data

/-! ## Labels of RFC 7468 sections 4 to 13 -/

/- RFC text (verbatim):
RFC 7468 4:
Sec. Label                  ASN.1 Type              Reference Module
----+----------------------+-----------------------+---------+----------
  5  CERTIFICATE            Certificate             [RFC5280] id-pkix1-e
  6  X509 CRL               CertificateList         [RFC5280] id-pkix1-e
  7  CERTIFICATE REQUEST    CertificationRequest    [RFC2986] id-pkcs10
  8  PKCS7                  ContentInfo             [RFC2315] id-pkcs7*
  9  CMS                    ContentInfo             [RFC5652] id-cms2004
 10  PRIVATE KEY            PrivateKeyInfo ::=      [RFC5208] id-pkcs8
                            OneAsymmetricKey        [RFC5958] id-aKPV1
 11  ENCRYPTED PRIVATE KEY  EncryptedPrivateKeyInfo [RFC5958] id-aKPV1
 12  ATTRIBUTE CERTIFICATE  AttributeCertificate    [RFC5755] id-acv2
 13  PUBLIC KEY             SubjectPublicKeyInfo    [RFC5280] id-pkix1-e

                        Figure 4: Convenience Guide
-/
inductive PemType where
  | certificate | crl | certificateRequest | pkcs7 | cms | privateKey | encryptedPrivateKey
  | attributeCertificate | publicKey
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 7468 5.1:
   Public-key certificates are encoded using the "CERTIFICATE" label.

RFC 7468 6:
   Certificate Revocation Lists (CRLs) are encoded using the "X509 CRL"
   label.

RFC 7468 7:
   PKCS #10 Certification Requests are encoded using the
   "CERTIFICATE REQUEST" label.

RFC 7468 8:
   PKCS #7 Cryptographic Message Syntax structures are encoded using the
   "PKCS7" label.

RFC 7468 9:
   Cryptographic Message Syntax structures are encoded using the "CMS"
   label.

RFC 7468 10:
   Unencrypted PKCS #8 Private Key Information Syntax structures
   (PrivateKeyInfo), renamed to Asymmetric Key Packages
   (OneAsymmetricKey), are encoded using the "PRIVATE KEY" label.

RFC 7468 11:
   Encrypted PKCS #8 Private Key Information Syntax structures
   (EncryptedPrivateKeyInfo), called the same in [RFC5958], are encoded
   using the "ENCRYPTED PRIVATE KEY" label.

RFC 7468 12:
   Attribute certificates are encoded using the "ATTRIBUTE CERTIFICATE"
   label.

RFC 7468 13:
   Public keys are encoded using the "PUBLIC KEY" label.
-/
def PemType.label : PemType → Bytes
  | .certificate => ascii "CERTIFICATE"
  | .crl => ascii "X509 CRL"
  | .certificateRequest => ascii "CERTIFICATE REQUEST"
  | .pkcs7 => ascii "PKCS7"
  | .cms => ascii "CMS"
  | .privateKey => ascii "PRIVATE KEY"
  | .encryptedPrivateKey => ascii "ENCRYPTED PRIVATE KEY"
  | .attributeCertificate => ascii "ATTRIBUTE CERTIFICATE"
  | .publicKey => ascii "PUBLIC KEY"

/- RFC text (verbatim):
RFC 7468 5.1:
   Historically, the label "X509 CERTIFICATE" and also less commonly
   "X.509 CERTIFICATE" have been used.  Generators conforming to this
   document MUST generate "CERTIFICATE" labels and MUST NOT generate
   "X509 CERTIFICATE" or "X.509 CERTIFICATE" labels.

RFC 7468 6:
   Generators conforming
   to this document MUST generate "X509 CRL" labels and MUST NOT
   generate "CRL" labels.

RFC 7468 8:
   Generators MUST NOT generate the "CERTIFICATE CHAIN" label.
-/
/-- The labels a conforming generator never emits. -/
def historicalLabel (l : Bytes) : Prop :=
  l = ascii "X509 CERTIFICATE" ∨ l = ascii "X.509 CERTIFICATE" ∨ l = ascii "CRL" ∨
    l = ascii "CERTIFICATE CHAIN"

/- RFC text (verbatim):
RFC 7468 5.1:
   Generators conforming to this
   document MUST generate "CERTIFICATE" labels and MUST NOT generate
   "X509 CERTIFICATE" or "X.509 CERTIFICATE" labels.

RFC 7468 6:
   Generators conforming
   to this document MUST generate "X509 CRL" labels and MUST NOT
   generate "CRL" labels.

RFC 7468 7:
   Generators
   conforming to this document MUST generate "CERTIFICATE REQUEST"
   labels.

RFC 7468 8:
   Generators MUST NOT generate the "CERTIFICATE CHAIN" label.
-/
/-- A conforming generator's textual encoding of `data` of type `t`. -/
def GeneratorEmits (t : PemType) (text data : Bytes) : Prop :=
  GeneratorOk text t.label data

/- RFC text (verbatim):
RFC 7468 5.1:
   Parsers SHOULD NOT
   treat "X509 CERTIFICATE" or "X.509 CERTIFICATE" as equivalent to
   "CERTIFICATE", but a valid exception may be for backwards
   compatibility (potentially together with a warning).

RFC 7468 6:
   Parsers SHOULD NOT treat "CRL" as equivalent
   to "X509 CRL".

RFC 7468 7:
   Parsers MAY treat "NEW CERTIFICATE REQUEST" as equivalent to
   "CERTIFICATE REQUEST".

RFC 7468 8:
   Parsers SHOULD NOT treat "CERTIFICATE CHAIN" as equivalent to
   "PKCS7".

RFC 7468 2:
   A conforming parser MAY interpret the contents as
   another label type but ought to be aware of the security implications
   discussed in the Security Considerations section.
-/
/-- The labels a parser reads as type `t`. `allowed` is what the RFC
permits (its MAYs, and the historical labels, which are SHOULD NOTs, not
MUST NOTs); `recommended` leaves out the historical labels. -/
structure ParserLabel (t : PemType) (l : Bytes) : Prop where
  allowed : l = t.label ∨ (t = .certificateRequest ∧ l = ascii "NEW CERTIFICATE REQUEST") ∨
    (t = .certificate ∧ (l = ascii "X509 CERTIFICATE" ∨ l = ascii "X.509 CERTIFICATE")) ∨
    (t = .crl ∧ l = ascii "CRL") ∨ (t = .pkcs7 ∧ l = ascii "CERTIFICATE CHAIN")

/- RFC text (verbatim):
RFC 7468 5.1:
   Parsers SHOULD NOT
   treat "X509 CERTIFICATE" or "X.509 CERTIFICATE" as equivalent to
   "CERTIFICATE", but a valid exception may be for backwards
   compatibility (potentially together with a warning).

RFC 7468 6:
   Parsers SHOULD NOT treat "CRL" as equivalent
   to "X509 CRL".

RFC 7468 8:
   Parsers SHOULD NOT treat "CERTIFICATE CHAIN" as equivalent to
   "PKCS7".
-/
/-- The labels a parser SHOULD read as type `t`. -/
def ParserLabelRecommended (t : PemType) (l : Bytes) : Prop :=
  ParserLabel t l ∧ ¬ historicalLabel l

/- RFC text (verbatim):
RFC 7468 5.1:
   The encoded data MUST be a BER (DER strongly preferred; see
   Appendix B) encoded ASN.1 Certificate structure as described in
   Section 4 of [RFC5280].

RFC 7468 13:
   The encoded
   data MUST be a BER (DER preferred; see Appendix B) encoded ASN.1
   SubjectPublicKeyInfo structure as described in Section 4.1.2.7 of
   [RFC5280].
-/
/-- The data of a CERTIFICATE is a Certificate and that of a PUBLIC KEY a
SubjectPublicKeyInfo, in DER (the only encoding these specifications
decode; BER that is not DER is not stated). The other types' contents are
not defined here. -/
def PemType.CarriesDer : PemType → Bytes → Prop
  | .certificate, data => ∃ c, X509Spec.Denotes data c
  | .publicKey, data => ∃ k : X509Spec.SubjectPublicKeyInfo,
      k.algorithm.algorithm.valid ∧ k.der.IsDer held ∧ k.der.encode = data
  | _, _ => True

/-! ## Examples (RFC 8410 4) -/

/- No RFC rule: the Ed25519 public key textual encoding printed in RFC 8410 4 -/
def rfc8410PublicKeyText : Bytes :=
  ascii "-----BEGIN PUBLIC KEY-----\nMCowBQYDK2VwAyEAGb9ECWmEzf6FQbrBZ9w7lshQhqowtrbLDFw4rXAxZuE=\n-----END PUBLIC KEY-----\n"

/- No RFC rule: the DER SubjectPublicKeyInfo that text carries (30 2a 30 05 06 03 2b 65 70 03 21 00 and the key) -/
def rfc8410PublicKeyDer : Bytes :=
  [0x30, 0x2a, 0x30, 0x05, 0x06, 0x03, 0x2b, 0x65, 0x70, 0x03, 0x21, 0x00,
    0x19, 0xbf, 0x44, 0x09, 0x69, 0x84, 0xcd, 0xfe, 0x85, 0x41, 0xba, 0xc1, 0x67, 0xdc, 0x3b, 0x96,
    0xc8, 0x50, 0x86, 0xaa, 0x30, 0xb6, 0xb6, 0xcb, 0x0c, 0x5c, 0x38, 0xad, 0x70, 0x31, 0x66, 0xe1]

/- No RFC rule: the base64 line of the RFC 8410 example -/
def rfc8410Base64 : Bytes := ascii "MCowBQYDK2VwAyEAGb9ECWmEzf6FQbrBZ9w7lshQhqowtrbLDFw4rXAxZuE="

/-- The base64 line of the RFC 8410 example is the conforming encoding of
its key. -/
theorem rfc8410_base64 : base64Encode rfc8410PublicKeyDer = rfc8410Base64 := by
  decide +kernel

/-- The RFC 8410 example is in the strict format. -/
theorem rfc8410_strict :
    StrictText rfc8410PublicKeyText PemType.publicKey.label PemType.publicKey.label rfc8410Base64 := by
  refine ⟨by decide +kernel, by decide +kernel, [0x0A], rfc8410Base64 ++ [0x0A], [0x0A],
    by decide +kernel, Or.inr (Or.inr rfl), ?_, Or.inr (Or.inr rfl)⟩
  refine ⟨[], rfc8410Base64, [], [0x0A], rfl, by simp, Or.inr (Or.inr rfl), by simp,
    by decide +kernel, by decide +kernel, by decide +kernel,
    base64Chars_of_all (by decide +kernel), ?_, by simp, by simp⟩
  exact Or.inr (Or.inl ⟨69, by decide, by decide +kernel⟩)

/-- The RFC 8410 example is what a conforming generator emits for its key
under PUBLIC KEY, and what it SHOULD emit. -/
theorem rfc8410_generated :
    GeneratorRecommended rfc8410PublicKeyText PemType.publicKey.label rfc8410PublicKeyDer := by
  refine ⟨⟨by decide +kernel, [], rfc8410Base64, [], [0x0A], [0x0A], [0x0A], ?_, by simp,
    by decide +kernel, by simp, rfl, by simp, Or.inr (Or.inr rfl), Or.inr (Or.inr rfl),
    Or.inr (Or.inr (Or.inr rfl)), by decide +kernel⟩, ?_⟩
  · simpa using rfc8410_base64.symm
  · rw [rfc8410_base64]
    exact rfc8410_strict

/-- A strict parser that checks the pad bits reads the example as the
key's DER SubjectPublicKeyInfo under PUBLIC KEY. -/
theorem rfc8410_parses :
    Parses ⟨.strict, false, true⟩ rfc8410PublicKeyText PemType.publicKey.label rfc8410PublicKeyDer :=
  ⟨PemType.publicKey.label, rfc8410Base64, rfc8410_strict, Or.inl rfl,
    0, by decide, rfc8410_base64.symm, fun _ => rfl⟩

end X509Spec.Pem
