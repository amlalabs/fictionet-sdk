import X509.Spec.ProtoSpec.DerContent

namespace X509Spec

open Classical

noncomputable section

/-! ### UTCTime and GeneralizedTime (X.690 11.7, 11.8; RFC 5280 4.1.2.5) -/

/- RFC text (verbatim):
ITU-T X.680 (02/2021) 46.2:
  46.2       The type consists of a calendar date, together with:
             a)    a local time of day, including midnight at the start of a day, but excluding midnight at the end of a day, to
                   an accuracy of:
                   1)   hours, minutes, and seconds (or seconds and fractions of a second to any number of decimal places);
                        or
                   2)   hours and minutes (or minutes and fractions of a minute to any number of decimal places); or
                   3)   hours (or hours and fractions of an hour to any number of decimal places); or
             b)    a UTC time of day, including midnight at the start of a day, but excluding midnight at the end of a day, to
                   any of the accuracies listed in a) above; or
             c)    a local time of day as specified in a) above, together with the difference between local time of day and
                   UTC.
                  NOTE – The time difference component is positive if the local time of day is ahead of UTC.

ITU-T X.680 (02/2021) 47.2:
  47.2       The type consists of values representing:
             a)   calendar date; and
             b)   time to a precision of one minute or one second; and
             c)   (optionally) a local time of day differential from coordinated universal time.
-/
structure DateTime where
  year : Nat
  month : Nat
  day : Nat
  hour : Nat
  minute : Nat
  second : Nat
  /-- Fractional-second digits (GeneralizedTime only). -/
  frac : List Nat
  deriving DecidableEq, Repr

/- RFC text (verbatim):
ITU-T X.680 (02/2021) 46.2:
  46.2       The type consists of a calendar date, together with:
             a)    a local time of day, including midnight at the start of a day, but excluding midnight at the end of a day, to
                   an accuracy of:
                   1)   hours, minutes, and seconds (or seconds and fractions of a second to any number of decimal places);
                        or
                   2)   hours and minutes (or minutes and fractions of a minute to any number of decimal places); or
                   3)   hours (or hours and fractions of an hour to any number of decimal places); or
             b)    a UTC time of day, including midnight at the start of a day, but excluding midnight at the end of a day, to
                   any of the accuracies listed in a) above; or
             c)    a local time of day as specified in a) above, together with the difference between local time of day and
                   UTC.
                  NOTE – The time difference component is positive if the local time of day is ahead of UTC.

ITU-T X.680 (02/2021) 47.3:
  47.3       The type is defined, using ASN.1, as follows:
             UTCTime ::= [UNIVERSAL 23] IMPLICIT VisibleString

  with the values of the VisibleString restricted to strings of characters which are the juxtaposition of:
             a)   the six digits YYMMDD where YY is the two low-order digits of the Christian year, MM is the month
                  (counting January as 01), and DD is the day of the month (01 to 31); and
             b)   either:
                  1)   the four digits hhmm where hh is hour (00 to 23) and mm is minutes (00 to 59); or
                  2)   the six digits hhmmss where hh and mm are as in 1) above, and ss is seconds (00 to 59); and
             c)   either:
                  1)   the character Z; or
                  2)   one of the characters + or -, followed by hhmm, where hh is hour and mm is minutes.
  The alternatives in b) above allow varying precisions in the specification of the time.

ITU-T X.690 (02/2021) 11.7.3:
  11.7.3 The fractional-seconds elements, if present, shall omit all trailing zeros; if the elements correspond to 0, they shall
  be wholly omitted, and the decimal point element also shall be omitted.
  Example
  A seconds element of "26.000" shall be represented as "26"; a seconds element of "26.5200" shall be represented as "26.52".
-/

/- RFC text (verbatim):
ITU-T X.680 (02/2021) 47.3:
  47.3       The type is defined, using ASN.1, as follows:
             UTCTime ::= [UNIVERSAL 23] IMPLICIT VisibleString

  with the values of the VisibleString restricted to strings of characters which are the juxtaposition of:
             a)   the six digits YYMMDD where YY is the two low-order digits of the Christian year, MM is the month
                  (counting January as 01), and DD is the day of the month (01 to 31); and
             b)   either:
                  1)   the four digits hhmm where hh is hour (00 to 23) and mm is minutes (00 to 59); or
                  2)   the six digits hhmmss where hh and mm are as in 1) above, and ss is seconds (00 to 59); and
             c)   either:
                  1)   the character Z; or
                  2)   one of the characters + or -, followed by hhmm, where hh is hour and mm is minutes.
  The alternatives in b) above allow varying precisions in the specification of the time.
  In alternative c) 1), the time is coordinated universal time. In alternative c) 2), the time (t1) specified by a) and b) above
  is the local time of day; the time differential (t2) specified by c) 2) above enables the coordinated universal time to be
  determined as follows:
             Coordinated universal time is t1 − t2

ITU-T X.690 (02/2021) 11.8:
  11.8      UTCTime
  11.8.1    The encoding shall terminate with "Z", as described in the ITU-T X.680 | ISO/IEC 8824-1 clause on UTCTime.

  11.8.2     The seconds element shall always be present.
  11.8.3     Midnight (GMT) shall be represented in the form:
             "YYMMDD000000Z"
  where "YYMMDD" represents the day following the midnight in question.

  11.8.4     Examples of valid representations
  "920521000000Z"
  "920622123421Z"
  "920722132100Z"

  11.8.5     Examples of invalid representations
             "920520240000Z"                     (midnight represented incorrectly)
             "9207221321Z"                         (seconds of "00" omitted)

RFC 5280 4.1.2.5.1:
4.1.2.5.1.  UTCTime

   The universal time type, UTCTime, is a standard ASN.1 type intended
   for representation of dates and time.  UTCTime specifies the year
   through the two low-order digits and time is specified to the
   precision of one minute or one second.  UTCTime includes either Z
   (for Zulu, or Greenwich Mean Time) or a time differential.

   For the purposes of this profile, UTCTime values MUST be expressed in
   Greenwich Mean Time (Zulu) and MUST include seconds (i.e., times are
   YYMMDDHHMMSSZ), even where the number of seconds is zero.  Conforming
   systems MUST interpret the year field (YY) as follows:

      Where YY is greater than or equal to 50, the year SHALL be
      interpreted as 19YY; and

      Where YY is less than 50, the year SHALL be interpreted as 20YY.
-/
/-- UTCTime in DER: YYMMDDHHMMSSZ (X.690 11.8; RFC 5280 4.1.2.5.1). YY of
50 or more means 19YY, below 50 means 20YY, so the year is 1950..2049. -/
def utcContent (d : DateTime) : Bytes :=
  (digits2 (d.year % 100) ++ digits2 d.month ++ digits2 d.day ++ digits2 d.hour ++
    digits2 d.minute ++ digits2 d.second ++ [90]).map UInt8.ofNat

/- RFC text (verbatim):
RFC 5280 4.1.2.5.1:
   For the purposes of this profile, UTCTime values MUST be expressed in
   Greenwich Mean Time (Zulu) and MUST include seconds (i.e., times are
   YYMMDDHHMMSSZ), even where the number of seconds is zero.  Conforming
   systems MUST interpret the year field (YY) as follows:

      Where YY is greater than or equal to 50, the year SHALL be
      interpreted as 19YY; and

      Where YY is less than 50, the year SHALL be interpreted as 20YY.

ITU-T X.680 (02/2021) 47.3:
  47.3       The type is defined, using ASN.1, as follows:
             UTCTime ::= [UNIVERSAL 23] IMPLICIT VisibleString

  with the values of the VisibleString restricted to strings of characters which are the juxtaposition of:
             a)   the six digits YYMMDD where YY is the two low-order digits of the Christian year, MM is the month
                  (counting January as 01), and DD is the day of the month (01 to 31); and
             b)   either:
                  1)   the four digits hhmm where hh is hour (00 to 23) and mm is minutes (00 to 59); or
                  2)   the six digits hhmmss where hh and mm are as in 1) above, and ss is seconds (00 to 59); and
             c)   either:
                  1)   the character Z; or
                  2)   one of the characters + or -, followed by hhmm, where hh is hour and mm is minutes.
  The alternatives in b) above allow varying precisions in the specification of the time.
-/
/-- UTCTime as RFC 5280 4.1.2.5.1 profiles it: years 1950 to 2049, seconds
present and no fractions, and contents that are UTCTime in DER by
`rfc/asn1` (`Asn1Spec.UtcTimeContent`: seconds 00 to 59, X.680 47.3, so a
leap second cannot be written in UTCTime). -/
def UtcOk (d : DateTime) : Prop :=
  1950 ≤ d.year ∧ d.year ≤ 2049 ∧ d.frac = [] ∧
    Asn1Spec.UtcTimeContent (utcContent d) ⟨d.year % 100, d.month, d.day, d.hour, d.minute, d.second⟩

/- RFC text (verbatim):
ITU-T X.680 (02/2021) 46.3:
  46.3       The type is defined, using ASN.1, as follows:
             GeneralizedTime ::= [UNIVERSAL 24] IMPLICIT VisibleString

  with the values of the VisibleString restricted to strings of characters which are either:
           a)   a specification of a calendar date followed by a local time of day, consisting of:
                1)   a string representing the calendar date, as specified in ISO 8601, 4.1.2.2 – Basic format); followed
                     by:
                        NOTE 1 – This specifies a four-digit representation of the year, a two-digit representation of the month and
                        a two-digit representation of the day, without use of separators.
                2) a string representing the time of day to an accuracy of one hour, one minute, one second, or
                fractions of a second (to any degree of accuracy), using either comma or full stop as the decimal sign (as
                specified in ISO 8601, 4.2.2.2 and 4.2.2.3 – Basic format); optionally followed by:
                3)   a decimal fraction of a minute if seconds are omitted, or a decimal fraction of an hour if minutes and
                     seconds are omitted (as specified in ISO 8601, 4.2.2.4); or
                        NOTE 2 – ISO 8601 specifies the use of either a comma or a full stop as the decimal sign. There are no
                        other separators present. It is recommended that in any given ASN.1 specification, either comma or full stop
                        be consistently used as the decimal sign.
           b)   a specification of a calendar date and a UTC time consisting of the characters in a) above followed by an
                upper-case letter Z; or

ITU-T X.690 (02/2021) 11.7:
  11.7      GeneralizedTime
  11.7.1    The encoding shall terminate with a "Z", as described in the Rec. ITU-T X.680 | ISO/IEC 8824-1 clause on
  GeneralizedTime.

  11.7.2    The seconds element shall always be present.
  11.7.3 The fractional-seconds elements, if present, shall omit all trailing zeros; if the elements correspond to 0, they shall
  be wholly omitted, and the decimal point element also shall be omitted.
  Example
  A seconds element of "26.000" shall be represented as "26"; a seconds element of "26.5200" shall be represented as "26.52".
  11.7.4    The decimal point element, if present, shall be the point option ".".
  11.7.5    Midnight (GMT) shall be represented in the form:
            "YYYYMMDD000000Z"
  where "YYYYMMDD" represents the day following the midnight in question.
  Example
  Examples of valid representations:
  "19920521000000Z"
  "19920622123421Z"
  "19920722132100.3Z"

  Examples of invalid representations:
            "19920520240000Z"                    (midnight represented incorrectly)
            "19920622123421.0Z"                  (spurious trailing zeros)
            "19920722132100.30Z"                 (spurious trailing zeros)

RFC 5280 4.1.2.5.2:
4.1.2.5.2.  GeneralizedTime

   The generalized time type, GeneralizedTime, is a standard ASN.1 type
   for variable precision representation of time.  Optionally, the
   GeneralizedTime field can include a representation of the time
   differential between local and Greenwich Mean Time.

   For the purposes of this profile, GeneralizedTime values MUST be
   expressed in Greenwich Mean Time (Zulu) and MUST include seconds
   (i.e., times are YYYYMMDDHHMMSSZ), even where the number of seconds
   is zero.  GeneralizedTime values MUST NOT include fractional seconds.
-/
/-- GeneralizedTime in DER: YYYYMMDDHHMMSS[.f+]Z with the point option "."
and no trailing zeros (X.690 11.7). -/
def genContent (d : DateTime) : Bytes :=
  (digits4 d.year ++ digits2 d.month ++ digits2 d.day ++ digits2 d.hour ++
    digits2 d.minute ++ digits2 d.second ++
    (if d.frac = [] then [] else 46 :: d.frac.map (· + 48)) ++ [90]).map UInt8.ofNat

/- RFC text (verbatim):
ITU-T X.680 (02/2021) 46.3:
  46.3       The type is defined, using ASN.1, as follows:
             GeneralizedTime ::= [UNIVERSAL 24] IMPLICIT VisibleString

  with the values of the VisibleString restricted to strings of characters which are either:
           a)   a specification of a calendar date followed by a local time of day, consisting of:
                1)   a string representing the calendar date, as specified in ISO 8601, 4.1.2.2 – Basic format); followed
                     by:
                        NOTE 1 – This specifies a four-digit representation of the year, a two-digit representation of the month and
                        a two-digit representation of the day, without use of separators.
                2) a string representing the time of day to an accuracy of one hour, one minute, one second, or
                fractions of a second (to any degree of accuracy), using either comma or full stop as the decimal sign (as
                specified in ISO 8601, 4.2.2.2 and 4.2.2.3 – Basic format); optionally followed by:
-/
/-- The asn1 value of a time, for `rfc/asn1`'s GeneralizedTime rules. -/
def DateTime.genTime (d : DateTime) : Asn1Spec.GenTime :=
  ⟨d.year, d.month, d.day, d.hour, d.minute, d.second, d.frac⟩

/-- A calendar date and time of day: a time GeneralizedTime can carry
(`rfc/asn1`'s `GenTimeContent`: a Gregorian date, `Asn1Spec.ValidDate`;
seconds up to 59, or 60 for a leap second at 23:59 on the last day of a
month; fraction digits without trailing zeros, X.690 11.7.3).
Applications may refuse a leap second (`Choice.leapSecond`). -/
def DateTime.Valid (d : DateTime) : Prop :=
  Asn1Spec.GenTimeContent (genContent d) d.genTime

/-! ### DER values (any type) -/

/- RFC text (verbatim):
RFC 5280 4.1:
   The X.509 v3 certificate basic syntax is as follows.  For signature
   calculation, the data that is to be signed is encoded using the ASN.1
   distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
   tag, length, value encoding system for each element.
-/
/-! The encoding tree, its octets and the DER rules of every universal type
are `rfc/asn1`'s: `Node`, `Node.encode`, and `Node.IsDer held`, which holds
when the tree is a DER encoding (`NodeEncodes .der`) whose universal values,
at any depth, have the DER contents of their types (`Node.intrinsic .der`),
the ISO/IEC 2022 strings read with the register `Charsets.Iso2022.held`.
Every typed value in this spec is also required to be such a tree, so these
rules apply to every TLV of a certificate, including open-type (ANY)
contents. -/

/-! ### Typed helpers -/

/- RFC text (verbatim):
ITU-T X.680 (02/2021) 8.4, Table 1:
       UNIVERSAL 16                       Sequence and Sequence-of types

ITU-T X.690 (02/2021) 8.9.1:
  8.9          Encoding of a sequence value
  8.9.1        The encoding of a sequence value shall be constructed.
-/
def seqDer (cs : List Node) : Node := .cons (Tag.univ 16) cs
/- RFC text (verbatim):
ITU-T X.680 (02/2021) 8.4, Table 1:
       UNIVERSAL 17                       Set and Set-of types

ITU-T X.690 (02/2021) 8.11.1:
  8.11         Encoding of a set value
  8.11.1       The encoding of a set value shall be constructed.
-/
def setDer (cs : List Node) : Node := .cons (Tag.univ 17) cs
/- RFC text (verbatim):
ITU-T X.680 (02/2021) 8.4, Table 1:
       UNIVERSAL 2                        Integer type

ITU-T X.690 (02/2021) 8.3.1:
  8.3.1        The encoding of an integer value shall be primitive. The contents octets shall consist of one or more octets.
-/
def intDer (v : Int) : Node := .prim (Tag.univ 2) (intContent v)
/- RFC text (verbatim):
ITU-T X.680 (02/2021) 8.4, Table 1:
       UNIVERSAL 1                        Boolean type

ITU-T X.690 (02/2021) 8.2.1:
  8.2.1        The encoding of a boolean value shall be primitive. The contents octets shall consist of a single octet.
-/
def boolDer (b : Bool) : Node := .prim (Tag.univ 1) (boolContent b)
/- RFC text (verbatim):
ITU-T X.680 (02/2021) 8.4, Table 1:
       UNIVERSAL 6                        Object identifier type

ITU-T X.690 (02/2021) 8.19.1:
  8.19.1      The encoding of an object identifier value shall be primitive.
-/
def oidDer (o : Oid) : Node := .prim (Tag.univ 6) o.content
/- RFC text (verbatim):
ITU-T X.680 (02/2021) 8.4, Table 1:
       UNIVERSAL 4                        Octetstring type

ITU-T X.690 (02/2021) 8.7.2:
  8.7.2     The primitive encoding contains zero, one or more contents octets equal in value to the octets in the data value, in
  the order they appear in the data value, and with the most significant bit of an octet of the data value aligned with the most
  significant bit of an octet of the contents octets.

ITU-T X.690 (02/2021) 10.2:
  10.2        String encoding forms
  For bitstring, octetstring and restricted character string types, the constructed form of encoding shall not be used. (Contrast
  with 8.23.6.)
-/
def octetsDer (b : Bytes) : Node := .prim (Tag.univ 4) b
/- RFC text (verbatim):
ITU-T X.680 (02/2021) 8.4, Table 1:
       UNIVERSAL 3                        Bitstring type

ITU-T X.690 (02/2021) 10.2:
  10.2        String encoding forms
  For bitstring, octetstring and restricted character string types, the constructed form of encoding shall not be used. (Contrast
  with 8.23.6.)
-/
def bitsDer (bs : List Bool) : Node := .prim (Tag.univ 3) (bitContent bs)

/- No RFC rule: maps an absent OPTIONAL component to no encoding -/
def optDer {α : Type} (x : Option α) (f : α → Node) : List Node :=
  match x with
  | some a => [f a]
  | none => []

end

end X509Spec
