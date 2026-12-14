/-! Verbatim standards quotes and overview extracted from `Asn1/Spec/ProtoSpec.lean` (part 3 of 3). -/

/- RFC text (verbatim):
X.690 8.23.10:
  8.23.10 For the UTF8String type, the octet string shall contain the octets specified in ISO/IEC 10646, Annex D. Announcers
  and escape sequences shall not be used, and each character shall be encoded in the smallest number of octets available for that
  character.

RFC 3629 3:
  3.  UTF-8 definition

     UTF-8 is defined by the Unicode Standard [UNICODE].  Descriptions and
     formulae can also be found in Annex D of ISO/IEC 10646-1 [ISO.10646]

     In UTF-8, characters from the U+0000..U+10FFFF range (the UTF-16
     accessible range) are encoded using sequences of 1 to 4 octets.  The
     only octet of a "sequence" of one has the higher-order bit set to 0,
     the remaining 7 bits being used to encode the character number.  In a
     sequence of n octets, n>1, the initial octet has the n higher-order
     bits set to 1, followed by a bit set to 0.  The remaining bit(s) of
     that octet contain bits from the number of the character to be
     encoded.  The following octet(s) all have the higher-order bit set to
     1 and the following bit set to 0, leaving 6 bits in each to contain
     bits from the character to be encoded.

     The table below summarizes the format of these different octet types.
     The letter x indicates bits available for encoding bits of the
     character number.

     Char. number range  |        UTF-8 octet sequence
        (hexadecimal)    |              (binary)
     --------------------+---------------------------------------------
     0000 0000-0000 007F | 0xxxxxxx
     0000 0080-0000 07FF | 110xxxxx 10xxxxxx
     0000 0800-0000 FFFF | 1110xxxx 10xxxxxx 10xxxxxx
     0001 0000-0010 FFFF | 11110xxx 10xxxxxx 10xxxxxx 10xxxxxx

     Encoding a character to UTF-8 proceeds as follows:

     1.  Determine the number of octets required from the character number
         and the first column of the table above.  It is important to note
         that the rows of the table are mutually exclusive, i.e., there is
         only one valid way to encode a given character.

     2.  Prepare the high-order bits of the octets as per the second
         column of the table.

     3.  Fill in the bits marked x from the bits of the character number,
         expressed in binary.  Start by putting the lowest-order bit of
         the character number in the lowest-order position of the last
         octet of the sequence, then put the next higher-order bit of the
         character number in the next higher-order position of that octet,
         etc.  When the x bits of the last octet are filled in, move on to
         the next to last octet, then to the preceding one, etc. until all
         x bits are filled in.

     The definition of UTF-8 prohibits encoding character numbers between
     U+D800 and U+DFFF, which are reserved for use with the UTF-16
     encoding form (as surrogate pairs) and do not directly represent
     characters.  When encoding in UTF-8 from UTF-16 data, it is necessary
     to first decode the UTF-16 data to obtain character numbers, which
     are then encoded in UTF-8 as described above.  This contrasts with
     CESU-8 [CESU-8], which is a UTF-8-like encoding that is not meant for
     use on the Internet.  CESU-8 operates similarly to UTF-8 but encodes
     the UTF-16 code values (16-bit quantities) instead of the character
     number (code point).  This leads to different results for character
     numbers above 0xFFFF; the CESU-8 encoding of those characters is NOT
     valid UTF-8.

     Decoding a UTF-8 character proceeds as follows:

     1.  Initialize a binary number with all bits set to 0.  Up to 21 bits
         may be needed.

     2.  Determine which bits encode the character number from the number
         of octets in the sequence and the second column of the table
         above (the bits marked x).

     3.  Distribute the bits from the sequence to the binary number, first
         the lower-order bits from the last octet of the sequence and
         proceeding to the left until no x bits are left.  The binary
         number is now equal to the character number.

     Implementations of the decoding algorithm above MUST protect against
     decoding invalid sequences.  For instance, a naive implementation may
     decode the overlong UTF-8 sequence C0 80 into the character U+0000,
     or the surrogate pair ED A1 8C ED BE B4 into U+233B4.  Decoding
     invalid sequences may have security consequences or cause other
     problems.  See Security Considerations (Section 10) below.
-/

/- RFC text (verbatim):
ECMA-35 13.2.1:
   13.2.1     Indication of type
              The first, or only, byte that follows the ESCAPE character in an escape sequence shall indicate the type of the
              escape sequence. The number of the code table column from which the bit combination of this byte is taken shall
              identify the type in accordance with the table 3.a. Each type of escape sequence shall be used for the purpose
              shown in table 3.a or in table 3.b.
                             Table 3.a - Types of escape sequence and corresponding indicators

                   Column No.           Type                            Function represented

                 00 and 01                 -        (shall not be used)
                 02                      nF         (see table 3.b)
                 03                      Fp         Private control function (see 6.5.3)
                 04 and 05                Fe        Control function in the C1 set (see 6.4.3)
                 06 and 07                Fs        Standardized single control function (see 6.5.1)
                 except 07/15

              In escape sequences of types Fp, Fe, and Fs the second byte (the type-indicator) shall also be the Final Byte. The
              notations Fp, Fe, and Fs respectively are also used when referring to the coded representations of control
              functions.
              The type "nF" in the above table indicates escape sequences of the series of types whose names are of the form
              nF where n may take any value from 0 to 15, as listed in table 3.b. Such escape sequences shall be of the form
              ESC I .. F where the notation ".." indicates that more than one Intermediate Byte may appear in the sequence.

X.690 8.23.5.3:
  8.23.5.3 Certain character string types shall not contain explicit escape sequences in their encodings; in all other cases, any
  escape sequence allowed by 8.23.5.1 can appear at any time, including at the start of the encoding. Table 3 lists the types for
  which explicit escape sequences are allowed.
-/

/- RFC text (verbatim):
ECMA-48 5.3:
  5.3    Elements of the C1 set
         These control functions are represented
         a) in a 7-bit code by 2-character escape sequences of the form ESC Fe, where ESC is represented by bit
            combination 01/11 and Fe is represented by a bit combination from 04/00 to 05/15;
                                                 - 9 -

  b) in an 8-bit code by bit combinations from 08/00 to 09/15; however, when the announcer sequence ESC
     02/00 04/06 according to Standard ECMA-35 is used, the control functions of the C1 set are represented
     by ESC Fe sequences as in a 7-bit code.
  The definitions and the coded representations of the control functions are specified in 8.3 (see also table 2a
  and table 2b).
  The unallocated bit combinations are reserved for future standardization and shall not be used. For the bit
  combinations 04/04 (see table 2a) and 08/04 (see table 2b) see F.8.2 in annex F.
  The 3-character escape sequences designating and invoking this C1 set are ESC 02/06 04/00 and ESC
  02/02 F.
  NOTE
  The use of these escape sequences implies that all control characters of this C1 set must be implemented.
  Table 2a - Bit combinations representing Fe for the control functions of the C1 set in the 7-bit code

                                                    Column number
                        Row number
                                                  04                  05
                              00                  --                 DCS
                              01                  --                 PU1
                              02                 BPH                 PU2
                              03                 NBH                 STS
                              04                  --                 CCH
                              05                 NEL                 MW
                              06                 SSA                 SPA
                              07                 ESA                 EPA
                              08                 HTS                 SOS
                              09                 HTJ                  --
                              10                 VTS                 SCI
                              11                 PLD                 CSI
                              12                 PLU                  ST
                              13                  RI                 OSC
                              14                 SS2                 PM
                              15                 SS3                 APC
                                                      - 10 -

            Table 2b - Bit combinations representing the control functions of the C1 set in an 8-bit code

                                                          Column number
                                Row number
                                                        08                  09
                                    00                  --                 DCS
                                    01                  --                 PU1
                                    02                 BPH                 PU2
                                    03                 NBH                 STS
                                    04                  --                 CCH
                                    05                 NEL                 MW
                                    06                 SSA                 SPA
                                    07                 ESA                 EPA
                                    08                 HTS                 SOS
                                    09                 HTJ                  --
                                    10                 VTS                 SCI
                                    11                 PLD                 CSI
                                    12                 PLU                  ST
                                    13                  RI                 OSC
                                    14                 SS2                 PM
                                    15                 SS3                 APC
-/

/- RFC text (verbatim):
ECMA-48 5.6:
  5.6     Control strings
          A control string is a string of bit combinations which may occur in the data stream as a logical entity for
          control purposes. A control string consists of an opening delimiter, a command string or a character string,
          and a terminating delimiter, the STRING TERMINATOR (ST).
          A command string is a sequence of bit combinations in the range 00/08 to 00/13 and 02/00 to 07/14.
          A character string is a sequence of any bit combination, except those representing START OF STRING
          (SOS) or STRING TERMINATOR (ST).
          The interpretation of the command string or the character string is not defined by this Standard, but instead
          requires prior agreement between the sender and the recipient of the data.
          The opening delimiters defined in this Standard are
          a) APPLICATION PROGRAM COMMAND                  (APC)
          b) DEVICE CONTROL STRING                        (DCS)
          c) OPERATING SYSTEM COMMAND                     (OSC)
          d) PRIVACY MESSAGE                              (PM)
          e) START OF STRING                              (SOS)

ECMA-48 8.3.109:
  8.3.109   SCI - SINGLE CHARACTER INTRODUCER
            Notation: (C1)
            Representation: 09/10 or ESC 05/10
            SCI and the bit combination following it are used to represent a control function or a graphic character.
            The bit combination following SCI must be from 00/08 to 00/13 or 02/00 to 07/14. The use of SCI is
            reserved for future standardization.
-/

/- RFC text (verbatim):
X.690 8.23.9:
  8.23.9     The C0 and C1 control functions of ISO/IEC 6429 may be used with the following exceptions.
     NOTE 1 – The effect of this subclause is to allow the useful control functions such as LF, CR, TAB, etc., while forbidding the use of
     escapes to other character sets.
     NOTE 2 – The C0 and C1 control functions are each encoded in two octets for BMPString and four for UniversalString.
          a) Announcer escape sequences defined in ISO/IEC 2022 shall not be used.
                      NOTE 3 – The assumed character coding environment is ISO/IEC 10646.
          b) Designating or identifying escape sequences defined in ISO/IEC 2022 shall not be used, including the identifying escape
                sequences permitted by ISO/IEC 10646, 17.2 and 17.4.
                      NOTE 4 – ASN.1 allows the use of the PermittedAlphabet subtype notation to select the set of allowed characters.
                      PermittedAlphabet is also used to select the level of implementation of ISO/IEC 10646. BMPString is always used
                      for the two-octet form and UniversalString for the four-octet form.
          c) Invoking escape sequence or control sequences of ISO/IEC 2022 shall not be used, such as SHIFT IN (SI), SHIFT OUT
                (SO), or LOCKING SHIFT FOR G3 (SS3)
          d) The coding shall conform to ISO/IEC 10646 and remain in that code set.
          e) Control sequences for identifying subsets of graphic characters according to ISO/IEC 10646, 16.3, shall not be used.
                      NOTE 5 – ASN.1 applications use subtyping to indicate subsets of the graphic characters of ISO/IEC 10646 and to
                      select the ISO/IEC 10646 cells that correspond to the control characters of ISO/IEC 6429.
          f) The escape sequences of ISO/IEC 10646, 16.5, shall not be used to switch to ISO/IEC 2022 codes.

ECMA-48 5.3:
  5.3    Elements of the C1 set
         These control functions are represented
         a) in a 7-bit code by 2-character escape sequences of the form ESC Fe, where ESC is represented by bit
            combination 01/11 and Fe is represented by a bit combination from 04/00 to 05/15;
                                                 - 9 -

  b) in an 8-bit code by bit combinations from 08/00 to 09/15; however, when the announcer sequence ESC
     02/00 04/06 according to Standard ECMA-35 is used, the control functions of the C1 set are represented
     by ESC Fe sequences as in a 7-bit code.
  The definitions and the coded representations of the control functions are specified in 8.3 (see also table 2a
  and table 2b).
  The unallocated bit combinations are reserved for future standardization and shall not be used. For the bit
  combinations 04/04 (see table 2a) and 08/04 (see table 2b) see F.8.2 in annex F.
  The 3-character escape sequences designating and invoking this C1 set are ESC 02/06 04/00 and ESC
  02/02 F.
  NOTE
  The use of these escape sequences implies that all control characters of this C1 set must be implemented.
  Table 2a - Bit combinations representing Fe for the control functions of the C1 set in the 7-bit code

                                                    Column number
                        Row number
                                                  04                  05
                              00                  --                 DCS
                              01                  --                 PU1
                              02                 BPH                 PU2
                              03                 NBH                 STS
                              04                  --                 CCH
                              05                 NEL                 MW
                              06                 SSA                 SPA
                              07                 ESA                 EPA
                              08                 HTS                 SOS
                              09                 HTJ                  --
                              10                 VTS                 SCI
                              11                 PLD                 CSI
                              12                 PLU                  ST
                              13                  RI                 OSC
                              14                 SS2                 PM
                              15                 SS3                 APC
                                                      - 10 -

            Table 2b - Bit combinations representing the control functions of the C1 set in an 8-bit code

                                                          Column number
                                Row number
                                                        08                  09
                                    00                  --                 DCS
                                    01                  --                 PU1
                                    02                 BPH                 PU2
                                    03                 NBH                 STS
                                    04                  --                 CCH
                                    05                 NEL                 MW
                                    06                 SSA                 SPA
                                    07                 ESA                 EPA
                                    08                 HTS                 SOS
                                    09                 HTJ                  --
                                    10                 VTS                 SCI
                                    11                 PLD                 CSI
                                    12                 PLU                  ST
                                    13                  RI                 OSC
                                    14                 SS2                 PM
                                    15                 SS3                 APC

ECMA-48 9:
  9       Transformation between 7-bit and 8-bit coded representations
          The control functions defined in this Standard can be coded in a 7-bit code as well as in an 8-bit code; both
          forms of coded representation are equivalent and in accordance with Standard ECMA-35.
          However, when data containing these control functions are transformed from a 7-bit to an 8-bit coded
          representation or vice versa, the transformation algorithm specified in Standard ECMA-35 may produce
          results which are formally in disagreement with this Standard.
          In order to make allowance for such unintended but unavoidable deviations, the formal rules are extended in
          the manner described below.
          In an 8-bit code, the bit combinations of columns 10 to 15 are permitted to represent
          − Parameter Bytes, Intermediate Bytes, and Final Bytes of a control sequence
          − the contents of the command string or the character string as part of a control string (see 5.6)
                                                  - 75 -

  − the operand of a single-shift control function.
  In these situations, the bit combinations in the range 10/00 to 15/14 shall have the same meanings as the
  corresponding bit combinations in the range 02/00 to 07/14.
  In a 7-bit code, the control functions SHIFT-OUT (SO) and SHIFT-IN (SI) are permitted to occur
  − between the CONTROL SEQUENCE INTRODUCER (CSI) and the Final Byte of a control sequence,
  − between the opening delimiter of a control string and the STRING TERMINATOR (ST),
  − between a single-shift control function and its operand.
  SO and SI have no effect on the interpretation of a control sequence, a control string or the operand of a
  single-shift control function, but they may, indeed, affect the meanings of bit combinations following in the
  data stream.
  - 76 -
                                                          - 77 -

                                                        Annex A
                                                      (informative)

                                  Formator functions and editor functions
-/

/- RFC text (verbatim):
X.690 10.2:
  10.2        String encoding forms
  For bitstring, octetstring and restricted character string types, the constructed form of encoding shall not be used. (Contrast
  with 8.23.6.)

X.680 41:
  41        Definition of restricted character string types
  This clause defines types whose values are restricted to sequences of zero, one or more characters from some
  specified collection of characters. The notation for referencing a restricted character string type shall be
  "RestrictedCharacterStringType":
                 RestrictedCharacterStringType ::=
                      BMPString
                 |    GeneralString

                   |    GraphicString
                   |    IA5String
                   |    ISO646String
                   |    NumericString
                   |    PrintableString
                   |    TeletexString
                   |    T61String
                   |    UniversalString
                   |    UTF8String
                   |    VideotexString
                   |    VisibleString

  Each "RestrictedCharacterStringType" alternative is defined by specifying:
             a)    the tag assigned to the type; and
             b)    a name (e.g., NumericString) by which the type is referenced; and
             c)    the characters in the collection of characters used in defining the type, by reference to a table listing the
                   character graphics or by reference to a registration number in the ISO International Register of Coded
                   Character Sets (see ISO International Register of Coded Character Sets to be used with Escape
                   Sequences), or by reference to ISO/IEC 10646.

                                        Table 8 – List of restricted character string types

                                                   Universal         Defining registration numbera), table number,
         Name for referencing the type                                                                                     Notes
                                                 class number        or Rec. ITU-T X.680 | ISO/IEC 8824-1 clause

       UTF8String                                      12          Subclause 41.16
       NumericString                                   18          Table 9                                                (Note 1)
       PrintableString                                 19          Table 10                                               (Note 1)
       TeletexString (T61String)                       20          6, 87, 102, 103, 106, 107, 126, 144, 150, 153, 156,    (Note 2)
                                                                   164, 165, 168 + SPACE + DELETE
       VideotexString                                  21          1, 13, 72, 73, 87, 89, 102, 108, 126, 128, 129, 144,   (Note 3)
                                                                   150, 153, 164, 165, 168 + SPACE + DELETE
       IA5String                                       22          1, 6 + SPACE + DELETE
       GraphicString                                   25          All G sets + SPACE
       VisibleString (ISO646String)                    26          6 + SPACE
       GeneralString                                   27          All G and all C sets + SPACE + DELETE
       UniversalString                                 28          See 41.6
       BMPString                                       30          See 41.15

  a)      The defining registration numbers are listed in ISO International Register of Coded Character Sets to be used with Escape
          Sequences.
  NOTE 1 – The type-style, size, colour, intensity, or other display characteristics are not significant.
  NOTE 2 – Register entries 6 and 156 can be used instead of 102 and 103.
  NOTE 3 – The entries corresponding to these registration numbers provide the functionality of CCITT Rec. T.100 and Rec. ITU-
  T T.101.

X.680 41.6:
  41.6    The characters which can appear in the UniversalString type are any of the characters allowed by
  ISO/IEC 10646.

X.680 41.7:
  41.7       Use of this type invokes the conformance requirements specified in ISO/IEC 10646.
       NOTE – Clause 42 defines an ASN.1 module containing a number of subtypes of this type for the "Collections of graphics
       characters for subsets" defined in ISO/IEC 10646, Annex A.

X.680 41.16:
  41.16  UTF8String is synonymous with UniversalString at the abstract level and can be used wherever
  UniversalString is used (subject to rules requiring distinct tags) but has a different tag and is a distinct type.
       NOTE – The encoding of UTF8String used by BER and PER is different from that of UniversalString, and for most text will
       be less verbose.

X.680 2:
  2           Normative references
  The following Recommendations and International Standards contain provisions which, through reference in this text,
  constitute provisions of this Recommendation | International Standard. At the time of publication, the editions indicated
  were valid. All Recommendations and Standards are subject to revision, and parties to agreements based on this
  Recommendation | International Standard are encouraged to investigate the possibility of applying the most recent
  edition of the Recommendations and Standards listed below. Members of IEC and ISO maintain registers of currently
  valid International Standards. The Telecommunication Standardization Bureau of the ITU maintains a list of currently
  valid ITU-T Recommendations.
        NOTE – This Recommendation | International Standard is based on ISO/IEC 10646:2003 and the Unicode standard version
        3.2.0:2002. It cannot be applied using later versions of these two standards.
-/

/- RFC text (verbatim):
X.690 8.23.5:
  8.23.5 For restricted character strings apart from UniversalString, UTF8String and BMPString, the octet string shall
  contain the octets specified in ISO/IEC 2022 for encodings in an 8-bit environment, using the escape sequence and character
  codings registered in accordance with ISO/IEC 2375.

X.690 11.4:
  11.4      GeneralString values
  The encoding of values of the GeneralString type (and all other restricted character string types defined by reference to the
  International Register of Coded Character Sets) shall generate escape sequences to designate and invoke a new register entry
  only when the register entry for the character is not currently designated as the G0, G1, G2, G3, C0, or C1 set. All designations
  and invocations shall be into the smallest numbered G or C set for which there is an escape sequence defined in the entry of
  the International Register of Coded Character Sets to be used with Escape Sequences.
     NOTE 1 – For the purposes of the above clause, G0 is the smallest numbered G set, followed by G1, G2, and G3 in order. C0 is the
     smallest numbered C set, followed by C1.
     NOTE 2 – Each character in a character string value is associated with a particular entry in the International Register of Coded Character
     Sets.

X.690 7.4:
  7.4          No alternative encodings are permitted by the Canonical Encoding Rules or Distinguished Encoding Rules.
-/

/- States no RFC rule: two decimal digits as characters. -/

/- States no RFC rule: four decimal digits as characters. -/

/- RFC text (verbatim):
X.680 46.3:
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
           c)   a specification of a calendar date, the local time, and the exact difference between local time of day and
                UTC as specified in ISO 8601, with the minutes component optionally omitted if the difference is an
                integral number of hours.
                        NOTE 3 – Early work on ASN.1 canonical encoding rules assumed that there was no actual concept of
                        accuracy, so that an abstract value that might be represented with a seconds component of 3.000 was
                        regarded as the same abstract value as one that was represented with a seconds component of 3, and forbade
                        the use of trailing zeros in canonical encoding fractional parts, and forbade the omission of seconds or
                        minutes and seconds. It also supported only the use of UTC time, not local time of day or local time of day
                        with a time difference component. This has not been changed in later editions of the ASN.1 standards, for
                        backwards compatibility. The TIME type (introduced into ASN.1 in 2004) recognizes that abstract values
                        can have an associated accuracy, and that (e.g.) the representations of seconds as 3.000 and 3 produces
                        different abstract values, and that local time of day and UTC specifications represent different abstract
                        values. The canonical encoding rules for TIME encode the full range of its abstract values, so use of TIME
                        may be preferred in new specifications to the use of GeneralizedTime.
           In case c), the part of the string formed as in case a) represents the local time of day (t1), and the (signed) time
                difference (t2) enables UTC to be determined. If t2 is positive, local time of day is ahead of UTC. We can
                thus determine UTC as:
           UTC is t1 − t2
  EXAMPLES
           Case a)
           "19851106210627.3"
           Local time of day 6 minutes, 27.3 seconds after 9 pm on 6 November 1985.
           Case b)
           "19851106210627.3Z"
           Coordinated universal time as above.
           Case c)
           "19851106210627.3-0500"
          Local time of day as in example a), with a coordinated universal time of 6 minutes, 27.3 seconds after 2 am on
-/

/- States no RFC rule: Gregorian month lengths (ISO 8601, not on disk), used by ValidDate. -/

/- RFC text (verbatim):
X.680 46.2:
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

X.680 47.2:
  47.2       The type consists of values representing:
             a)   calendar date; and
             b)   time to a precision of one minute or one second; and
             c)   (optionally) a local time of day differential from coordinated universal time.
-/

/- RFC text (verbatim):
X.680 47.3:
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
  EXAMPLE 1 – If local time of day is 7am on 2 January 1982 and coordinated universal time is 12 noon on 2 January
  1982, the value of UTCTime is either of:
             –    "8201021200Z"; or
             –    "8201020700-0500".

  EXAMPLE 2 – If local time of day is 7am on 2 January 2001 and coordinated universal time is 12 noon on 2 January
  2001, the value of UTCTime is either of:
             –    "0101021200Z"; or
             –    "0101020700-0500".

X.690 11.8.1:
  11.8.1    The encoding shall terminate with "Z", as described in the ITU-T X.680 | ISO/IEC 8824-1 clause on UTCTime.
-/

/- RFC text (verbatim):
X.680 46.3:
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
           c)   a specification of a calendar date, the local time, and the exact difference between local time of day and
                UTC as specified in ISO 8601, with the minutes component optionally omitted if the difference is an
                integral number of hours.
                        NOTE 3 – Early work on ASN.1 canonical encoding rules assumed that there was no actual concept of
                        accuracy, so that an abstract value that might be represented with a seconds component of 3.000 was
                        regarded as the same abstract value as one that was represented with a seconds component of 3, and forbade
                        the use of trailing zeros in canonical encoding fractional parts, and forbade the omission of seconds or
                        minutes and seconds. It also supported only the use of UTC time, not local time of day or local time of day
                        with a time difference component. This has not been changed in later editions of the ASN.1 standards, for
                        backwards compatibility. The TIME type (introduced into ASN.1 in 2004) recognizes that abstract values
                        can have an associated accuracy, and that (e.g.) the representations of seconds as 3.000 and 3 produces
                        different abstract values, and that local time of day and UTC specifications represent different abstract
                        values. The canonical encoding rules for TIME encode the full range of its abstract values, so use of TIME
                        may be preferred in new specifications to the use of GeneralizedTime.
           In case c), the part of the string formed as in case a) represents the local time of day (t1), and the (signed) time
                difference (t2) enables UTC to be determined. If t2 is positive, local time of day is ahead of UTC. We can
                thus determine UTC as:
           UTC is t1 − t2
  EXAMPLES
           Case a)
           "19851106210627.3"
           Local time of day 6 minutes, 27.3 seconds after 9 pm on 6 November 1985.
           Case b)
           "19851106210627.3Z"
           Coordinated universal time as above.
           Case c)
           "19851106210627.3-0500"
          Local time of day as in example a), with a coordinated universal time of 6 minutes, 27.3 seconds after 2 am on

X.690 11.7.1:
  11.7.1    The encoding shall terminate with a "Z", as described in the Rec. ITU-T X.680 | ISO/IEC 8824-1 clause on
  GeneralizedTime.
-/

/- RFC text (verbatim):
X.690 8.2.1:
  8.2.1        The encoding of a boolean value shall be primitive. The contents octets shall consist of a single octet.

X.690 8.2.2:
  8.2.2        If the boolean value is:
               FALSE

  the octet shall be zero.
  If the boolean value is
               TRUE

  the octet shall have any non-zero value, as a sender's option.
  EXAMPLE
  If of type BOOLEAN, the value TRUE can be encoded as:

                                            Boolean                    Length                    Contents

                                              0116                       0116                       FF16

X.690 11.1:
  11.1        Boolean values
  If the encoding represents the boolean value TRUE, its single contents octet shall have all eight bits set to one. (Contrast with
  8.2.2.)

X.690 8.3.1:
  8.3.1        The encoding of an integer value shall be primitive. The contents octets shall consist of one or more octets.

X.690 8.3.2:
  8.3.2      If the contents octets of an integer value encoding consist of more than one octet, then the bits of the first octet and
  bit 8 of the second octet:
               a)    shall not all be ones; and
               b)    shall not all be zero.
                    NOTE – These rules ensure that an integer value is always encoded in the smallest possible number of octets.

X.690 8.4:
  8.4          Encoding of an enumerated value
  The encoding of an enumerated value shall be that of the integer value with which it is associated.
        NOTE – It is primitive.

X.690 8.6.2:
  8.6.2        The contents octets for the primitive encoding shall contain an initial octet followed by zero, one or more subsequent
  octets.

X.690 8.7.2:
  8.7.2     The primitive encoding contains zero, one or more contents octets equal in value to the octets in the data value, in
  the order they appear in the data value, and with the most significant bit of an octet of the data value aligned with the most
  significant bit of an octet of the contents octets.

X.690 8.8.2:
  8.8.2        The contents octets shall not contain any octets.
        NOTE – The length octet is zero.

  EXAMPLE
  If of type NULL, the NULL value can be encoded as:
               Null Length
               0516 0016

X.690 8.19.2:
  8.19.2 The contents octets shall be an (ordered) list of encodings of subidentifiers (see 8.19.3 and 8.19.4) concatenated
  together.
  Each subidentifier is represented as a series of (one or more) octets. Bit 8 of each octet indicates whether it is the last in the
  series: bit 8 of the last octet is zero; bit 8 of each preceding octet is one. Bits 7 to 1 of the octets in the series collectively
  encode the subidentifier. Conceptually, these groups of bits are concatenated to form an unsigned binary number whose most
  significant bit is bit 7 of the first octet and whose least significant bit is bit 1 of the last octet. The subidentifier shall be
  encoded in the fewest possible octets, that is, the leading octet of the subidentifier shall not have the value 80 16.

X.690 8.23.2:
  8.23.2     Each data value shall be encoded independently of other data values of the same type.

X.690 8.25:
  8.25       Encoding for values of the useful types
  The following "useful types" shall be encoded as if they had been replaced by their definitions given in clauses 46-48 of Rec.
  ITU-T X.680 | ISO/IEC 8824-1:
             –      generalized time;
             –      universal time;
             –      object descriptor.

X.690 10.2:
  10.2        String encoding forms
  For bitstring, octetstring and restricted character string types, the constructed form of encoding shall not be used. (Contrast
  with 8.23.6.)
-/

/- States no RFC rule: names the clause invalid contents break; X.690 defines no error codes. -/

