/-! Verbatim RFC quotes for `Asn1.Spec.Ber` (part 2). -/

/- RFC text (verbatim):
X.690 11.7:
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
-/

/- RFC text (verbatim):
X.690 8.23.5:
  8.23.5 For restricted character strings apart from UniversalString, UTF8String and BMPString, the octet string shall
  contain the octets specified in ISO/IEC 2022 for encodings in an 8-bit environment, using the escape sequence and character
  codings registered in accordance with ISO/IEC 2375.
  8.23.5.1 An escape sequence shall not be used unless it is one of those specified by one of the registration numbers used to
  define the character string type in Rec. ITU-T X.680 | ISO/IEC 8824-1.
  8.23.5.2 At the start of each string, certain registration numbers shall be assumed to be designated as G0 and/or C0 and/or
  C1, and invoked (using the terminology of ISO/IEC 2022). These are specified for each type in Table 3, together with the
  assumed escape sequence they imply.

                                                  Table 3 – Use of escape sequences

                                        Assumed G0         Assumed C0 & C1             Assumed escape
                                                                                                                   Explicit escape
                 Type                   (Registration        (Registration               sequence(s)
                                                                                       and locking shift             sequences
                                          number)              number)
                                                                                                                      allowed?
                                                                                      (where applicable)

           NumericString                      6                   None            ESC 2/8 4/2 LS0                        No
         PrintableString                      6                   None            ESC 2/8 4/2 LS0                        No
           TeletexString                    102                  106 (C0)         ESC 2/8 7/5 LS0                        Yes
            (T61String)                                          107 (C1)         ESC 2/1 4/5
                                                                                  ESC 2/2 4/8
           VideotexString                   102                  1 (C0)           ESC 2/8 7/5 LS0                        Yes
                                                                 73 (C1)          ESC 2/1 4/0
                                                                                  ESC 2/2 4/1
           VisibleString                      6                   None            ESC 2/8 4/2 LS0                        No
           (ISO646String)
              IA5String                       6                   1 (C0)          ESC 2/8 4/2 LS0                        No
                                                                                  ESC 2/1 4/0
           GraphicString                      6                   None            ESC 2/8 4/2 LS0                        Yes
           GeneralString                      6                   1 (C0)          ESC 2/8 4/2 LS0                        Yes
                                                                                  ESC 2/1 4/0
       NOTE – Many of the commonly used characters (for example, A-Z) appear in a number of character repertoires with individual
       registration numbers and escape sequences. Where ASN.1 types allow escape sequences, a number of encodings may be possible for
       a particular character string (see also 7.3).

  8.23.5.3 Certain character string types shall not contain explicit escape sequences in their encodings; in all other cases, any
  escape sequence allowed by 8.23.5.1 can appear at any time, including at the start of the encoding. Table 3 lists the types for
  which explicit escape sequences are allowed.
  8.23.5.4 Announcers shall not be used unless explicitly permitted by the user of ASN.1.
       NOTE – The choice of ASN.1 type provides a limited form of announcer functionality. Specific application protocols may choose to
       carry announcers in other protocol elements, or to specify in detail the manner of use of announcers.

  EXAMPLE
  With the ASN.1 type definition:
  Name ::= VisibleString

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
-/

/- RFC text (verbatim):
X.690 8.23:
  8.23       Encoding for values of the restricted character string types
  8.23.1     The data value consists of a string of characters from the character set specified in the ASN.1 type definition.
  8.23.2     Each data value shall be encoded independently of other data values of the same type.

  8.23.3      Each character string type shall be encoded as if it had been declared:
  [UNIVERSAL x] IMPLICIT OCTET STRING

  where x is the number of the universal class tag assigned to the character string type in Rec. ITU-T X.680 | ISO/IEC 8824-1.
  The value of the octet string is specified in 8.23.4 and 8.23.5.
  8.23.4 Where a character string type is specified in Rec. ITU-T X.680 | ISO/IEC 8824-1 by direct reference to an
  enumerating table (NumericString and PrintableString), the value of the octet string shall be that specified in 8.23.5
  for a VisibleString type with the same character string value.
  8.23.5 For restricted character strings apart from UniversalString, UTF8String and BMPString, the octet string shall
  contain the octets specified in ISO/IEC 2022 for encodings in an 8-bit environment, using the escape sequence and character
  codings registered in accordance with ISO/IEC 2375.
  8.23.5.1 An escape sequence shall not be used unless it is one of those specified by one of the registration numbers used to
  define the character string type in Rec. ITU-T X.680 | ISO/IEC 8824-1.
  8.23.5.2 At the start of each string, certain registration numbers shall be assumed to be designated as G0 and/or C0 and/or
  C1, and invoked (using the terminology of ISO/IEC 2022). These are specified for each type in Table 3, together with the
  assumed escape sequence they imply.

                                                  Table 3 – Use of escape sequences

                                        Assumed G0         Assumed C0 & C1             Assumed escape
                                                                                                                   Explicit escape
                 Type                   (Registration        (Registration               sequence(s)
                                                                                       and locking shift             sequences
                                          number)              number)
                                                                                                                      allowed?
                                                                                      (where applicable)

           NumericString                      6                   None            ESC 2/8 4/2 LS0                        No
         PrintableString                      6                   None            ESC 2/8 4/2 LS0                        No
           TeletexString                    102                  106 (C0)         ESC 2/8 7/5 LS0                        Yes
            (T61String)                                          107 (C1)         ESC 2/1 4/5
                                                                                  ESC 2/2 4/8
           VideotexString                   102                  1 (C0)           ESC 2/8 7/5 LS0                        Yes
                                                                 73 (C1)          ESC 2/1 4/0
                                                                                  ESC 2/2 4/1
           VisibleString                      6                   None            ESC 2/8 4/2 LS0                        No
           (ISO646String)
              IA5String                       6                   1 (C0)          ESC 2/8 4/2 LS0                        No
                                                                                  ESC 2/1 4/0
           GraphicString                      6                   None            ESC 2/8 4/2 LS0                        Yes
           GeneralString                      6                   1 (C0)          ESC 2/8 4/2 LS0                        Yes
                                                                                  ESC 2/1 4/0
       NOTE – Many of the commonly used characters (for example, A-Z) appear in a number of character repertoires with individual
       registration numbers and escape sequences. Where ASN.1 types allow escape sequences, a number of encodings may be possible for
       a particular character string (see also 7.3).

  8.23.5.3 Certain character string types shall not contain explicit escape sequences in their encodings; in all other cases, any
  escape sequence allowed by 8.23.5.1 can appear at any time, including at the start of the encoding. Table 3 lists the types for
  which explicit escape sequences are allowed.
  8.23.5.4 Announcers shall not be used unless explicitly permitted by the user of ASN.1.
       NOTE – The choice of ASN.1 type provides a limited form of announcer functionality. Specific application protocols may choose to
       carry announcers in other protocol elements, or to specify in detail the manner of use of announcers.

  EXAMPLE
  With the ASN.1 type definition:
  Name ::= VisibleString

  a value:
  "Jones"

  can be encoded (primitive form) as:
             VisibleString      Length           Contents
             1A16               0516             4A6F6E657316
  or (constructor form, definite length) as:
             VisibleString      Length           Contents
             3A16               0916
                                                 OctetString           Length         Contents
                                                 0416                  0316           4A6F6E16
                                                 OctetString           Length         Contents
                                                 0416                  0216           657316
  or (constructor form, indefinite length) as:
             VisibleString      Length           Contents
             3A16               8016
                                                 OctetString           Length         Contents
                                                 0416                  0316           4A6F6E16
                                                 OctetString           Length         Contents
                                                 0416                  0216           657316
                                                 EOC                   Length
                                                 0016                  0016
  8.23.6 The above example illustrates three of the (many) possible forms available as a sender's option. Receivers are
  required to handle all permitted forms (see 7.3).
  8.23.7 For the UniversalString type, the octet string shall contain the octets specified in ISO/IEC 10646, using the 4-
  octet canonical form (see 13.2 of ISO/IEC 10646). Signatures shall not be used. Control functions may be used provided they
  satisfy the restrictions imposed by 8.23.9.
  8.23.8 For the BMPString type, the octet string shall contain the octets specified in ISO/IEC 10646, using the 2-octet BMP
  form (see 13.1 of ISO/IEC 10646). Signatures shall not be used. Control functions may be used provided they satisfy the
  restrictions imposed by 8.23.9.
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

  8.23.10 For the UTF8String type, the octet string shall contain the octets specified in ISO/IEC 10646, Annex D. Announcers
  and escape sequences shall not be used, and each character shall be encoded in the smallest number of octets available for that
  character.
-/

/- RFC text (verbatim):
X.690 8.18:
  8.18        Encoding of a value of the external type
  8.18.1 The encoding of a value of the external type shall be the BER encoding of the following sequence type, assumed to
  be defined in an environment of EXPLICIT TAGS, with a value as specified in the subclauses below:
  [UNIVERSAL 8] IMPLICIT SEQUENCE {
                     direct-reference                                 OBJECT IDENTIFIER OPTIONAL,
                     indirect-reference                               INTEGER OPTIONAL,
                     data-value-descriptor                            ObjectDescriptor OPTIONAL,
                     encoding                                         CHOICE {
                     single-ASN1-type                                       [0] ABSTRACT-SYNTAX.&Type,
                     octet-aligned                                           [1] IMPLICIT OCTET STRING,
                     arbitrary                                               [2] IMPLICIT BIT STRING } }
     NOTE – This sequence type differs from that in Rec. ITU-T X.680 | ISO/IEC 8824-1 for historical reasons.

  8.18.2 The value of the fields depends on the abstract value being transmitted, which is a value of the type specified in
-/

/- RFC text (verbatim):
X.680 36.5:
  36.5     The associated type for value definition and subtyping, assuming an automatic tagging environment, is (with
  normative comments):
  SEQUENCE {
  identification                            CHOICE {
             syntaxes                              SEQUENCE {
                  abstract                            OBJECT IDENTIFIER,
                  transfer                            OBJECT IDENTIFIER }
                 -- Abstract and transfer syntax object identifiers --,
                 syntax                                     OBJECT IDENTIFIER
                 -- A single object identifier for identification of the abstract
                 -- and transfer syntaxes --,
                 presentation-context-id                    INTEGER
                 -- (Applicable only to OSI environments)
                 -- The negotiated OSI presentation context identifies the
                 -- abstract and transfer syntaxes --,
                 context-negotiation                        SEQUENCE {
                 presentation-context-id                    INTEGER,
                 transfer-syntax                            OBJECT IDENTIFIER }
                 -- (Applicable only to OSI environments)
                 -- Context-negotiation in progress, presentation-context-id
                 -- identifies only the abstract syntax
                 -- so the transfer syntax shall be specified --,
                 transfer-syntax                            OBJECT IDENTIFIER
                 -- The type of the value (for example, specification that it is
                 -- the value of an ASN.1 type)
                 -- is fixed by the application designer (and hence known to both
                 -- sender and receiver). This
                 -- case is provided primarily to support
                 -- selective-field-encryption (or other encoding
                 -- transformations) of an ASN.1 type --,
                 fixed                                      NULL
                 -- The data value is the value of a fixed ASN.1 type (and hence
                 -- known to both sender
                 -- and receiver) -- },
            data-value-descriptor                      ObjectDescriptor OPTIONAL
                 -- This provides human-readable identification of the class of the
                 -- value --,
  data-value                                OCTET STRING }
  ( WITH COMPONENTS {
            ... ,
            data-value-descriptor ABSENT } )
     NOTE – The embedded-pdv type does not allow the inclusion of a data-value-descriptor value. However, the definition of
     the associated type provided here underlies the commonalities which exist between the embedded-pdv type, the external type and
     the unrestricted character string type.

X.680 44.5:
  44.5     The associated type for value definition and subtyping, assuming an automatic tagging environment, is (with
  normative comments):
  SEQUENCE {
  identification                               CHOICE {
             syntaxes                                 SEQUENCE {
                  abstract                               OBJECT IDENTIFIER,
                  transfer                               OBJECT IDENTIFIER }
                                -- Abstract and transfer syntax object identifiers --,
                   syntax                                            OBJECT IDENTIFIER
                                -- A single object identifier for identification of the
                                -- abstract and transfer syntaxes --,
              presentation-context-id                           INTEGER
                                -- (Applicable only to OSI environments)
                                -- The negotiated OSI presentation context identifies the
                                -- abstract and transfer syntaxes --,
                   context-negotiation                               SEQUENCE {
                   presentation-context-id                           INTEGER,
                   transfer-syntax                                   OBJECT IDENTIFIER }
                   -- (Applicable only to OSI environments)
                   -- Context-negotiation in progress, presentation-context-id
                   -- identifies only the
                   -- abstract-syntax, so the transfer syntax shall be specified --,
                   transfer-syntax                                          OBJECT IDENTIFIER
                   -- The type of the value (for example, specification that it is
                   -- the value of an ASN.1 type) is fixed by the application
                   -- designer (and hence known to both sender and receiver). This
                   -- case is provided primarily to support
                   -- selective-field-encryption (or other encoding
                   -- transformations) of an ASN.1 type --,
                   fixed                                                    NULL

                   -- The data value is the value of a fixed ASN.1 type (and hence
                   -- known to both sender and receiver) -- },
             data-value-descriptor                       ObjectDescriptor OPTIONAL
                   -- This provides human-readable identification of the class of
                   -- the value --,
  string-value                              OCTET STRING }
  ( WITH COMPONENTS {
             ... ,
             data-value-descriptor ABSENT } )
      NOTE – The unrestricted character string type does not allow the inclusion of a data-value-descriptor value together with
      the identification. However, the definition of the associated type provided here underlies the commonalities which exist
      between the embedded-pdv type, the external type and the unrestricted character string type.
-/

/- RFC text (verbatim):
X.690 8.17:
  8.17        Encoding of a value of the embedded-pdv type
  8.17.1  The encoding of a value of the embedded-pdv type shall be the BER encoding of the type as defined in 36.5 of Rec.
  ITU-T X.680 | ISO/IEC 8824-1.
  8.17.2     The contents of the data-value OCTET STRING shall be the encoding of the abstract data value of the embedded-
  pdv type [see 36.3 a) in Rec. ITU-T X.680 | ISO/IEC 8824-1] using the identified transfer syntax, and the value of all other fields
  shall be the same as the values appearing in the abstract value.

X.690 8.24:
  8.24       Encoding for values of the unrestricted character string type
  8.24.1    The encoding of a value of the unrestricted character string type shall be the BER encoding of the type as defined in
-/

/- RFC text (verbatim):
X.690 10.3:
  10.3        Set components
  The encodings of the component values of a set value shall appear in an order determined by their tags as specified in 8.6 of
  Rec. ITU-T X.680 | ISO/IEC 8824-1.
       NOTE – Where a component of the set is an untagged choice type, the location of that component in the ordering will depend on the
       tag of the choice component being encoded.

X.690 11.6:
  11.6      Set-of components
  The encodings of the component values of a set-of value shall appear in ascending order, the encodings being compared as
  octet strings with the shorter components being padded at their trailing end with 0-octets.
     NOTE – The padding octets are for comparison purposes only and do not appear in the encodings.
-/

/- RFC text (verbatim):
X.680 8.4 Table 1:
  8.4        Table 1 summarizes the assignment of tags in the universal class which are specified in this Recommendation
  | International Standard.

X.690 8.15:
  8.15      Encoding of an open type
  The value of an open type is also a value of some (other) ASN.1 type. The encoding of such a value shall be the complete
  encoding herein specified for the value considered as being of that other type.
-/

/- RFC text (verbatim):
X.690 8.1.4:
  8.1.4      Contents octets
  The contents octets shall consist of zero, one or more octets, and shall encode the data value as specified in subsequent clauses.
      NOTE – The contents octets depend on the type of the data value; subsequent clauses follow the same sequence as the definition of
      types in ASN.1.

X.690 8.15:
  8.15      Encoding of an open type
  The value of an open type is also a value of some (other) ASN.1 type. The encoding of such a value shall be the complete
  encoding herein specified for the value considered as being of that other type.
-/

/- RFC text (verbatim):
X.690 10:
  10        Distinguished encoding rules
  The encoding of a data values employed by the distinguished encoding rules is the basic encoding described in clause 8,
  together with the following restrictions and those also listed in clause 11.

X.690 8.1.4:
  8.1.4      Contents octets
  The contents octets shall consist of zero, one or more octets, and shall encode the data value as specified in subsequent clauses.
-/

/- RFC text (verbatim):
X.690 11.5:
  11.5      Set and sequence components with default value
  The encoding of a set value or sequence value shall not include an encoding for any component value which is equal to its
  default value.

X.690 8.1:
  8.1          General rules for encoding
  8.1.1        Structure of an encoding
  8.1.1.1      The encoding of a data value shall consist of four components which shall appear in the following order:
               a)   identifier octets (see 8.1.2);
               b)   length octets (see 8.1.3);
               c)   contents octets (see 8.1.4);
               d)   end-of-contents octets (see 8.1.5).
  8.1.1.2      The end-of-contents octets shall not be present unless the value of the length octets requires them to be present (see
  8.1.3).

  8.1.1.3 Figure 1 illustrates the structure of an encoding (primitive or constructed). Figure 2 illustrates an alternative
  constructed encoding.

                                                   Figure 1 – Structure of an encoding

                                            Figure 2 – An alternative constructed encoding

  8.1.1.4 Encodings specified in this Recommendation | International Standard are not affected by either the ASN.1 subtype
  notation or the ASN.1 type extensibility notation.
      NOTE – This means that all constraint notation is ignored when determining encodings, and all extensibility markers in CHOICE,
      SEQUENCE and SET are ignored, with the extensions treated as if they were in the extension root of the type.

  8.1.1.5 There are no encoding instructions (see Rec. ITU-T X.680 | ISO/IEC 8824-1, 3.8.27) defined for the encoding rules
  specified in this Recommendation | International Standard.

  8.1.2     Identifier octets
  8.1.2.1   The identifier octets shall encode the ASN.1 tag (class and number) of the type of the data value.
  8.1.2.2 For tags with a number ranging from zero to 30 (inclusive), the identifier octets shall comprise a single octet encoded
  as follows:
            a)   bits 8 and 7 shall be encoded to represent the class of the tag as specified in Table 1;
            b)   bit 6 shall be a zero or a one according to the rules of 8.1.2.5;
            c)   bits 5 to 1 shall encode the number of the tag as a binary integer with bit 5 as the most significant bit.

                                                    Table 1 – Encoding of class of tag

                                                Class                      Bit 8            Bit 7

                                Universal                                   0                 0
                                Application                                 0                 1
                                Context-specific                            1                 0
                                Private                                     1                 1

  8.1.2.3 Figure 3 illustrates the form of an identifier octet for a type with a tag whose number is in the range zero
  to 30 (inclusive).

                                           Figure 3 – Identifier octet (low tag number)
  8.1.2.4 For tags with a number greater than or equal to 31, the identifier shall comprise a leading octet followed by one or
  more subsequent octets.
  8.1.2.4.1 The leading octet shall be encoded as follows:
            a)   bits 8 and 7 shall be encoded to represent the class of the tag as listed in Table 1;
            b)   bit 6 shall be a zero or a one according to the rules of 8.1.2.5;
            c)   bits 5 to 1 shall be encoded as 111112.
  8.1.2.4.2 The subsequent octets shall encode the number of the tag as follows:
            a)   bit 8 of each octet shall be set to one unless it is the last octet of the identifier octets;
            b)   bits 7 to 1 of the first subsequent octet, followed by bits 7 to 1 of the second subsequent octet, followed in turn
                 by bits 7 to 1 of each further octet, up to and including the last subsequent octet in the identifier octets shall be
                 the encoding of an unsigned binary integer equal to the tag number, with bit 7 of the first subsequent octet as
                 the most significant bit;
            c)   bits 7 to 1 of the first subsequent octet shall not all be zero.
  8.1.2.4.3 Figure 4 illustrates the form of the identifier octets for a type with a tag whose number is greater than 30.

                                          Figure 4 – Identifier octets (high tag number)
  8.1.2.5   Bit 6 shall be set to zero if the encoding is primitive, and shall be set to one if the encoding is constructed.
     NOTE – Subsequent subclauses specify whether the encoding is primitive or constructed for each type.

  8.1.2.6 Rec. ITU-T X.680 | ISO/IEC 8824-1 specifies that the tag of a type defined using the CHOICE keyword takes the
  value of the tag of the type from which the chosen data value is taken.
  8.1.2.7 Rec. ITU-T X.681 | ISO/IEC 8824-2, 14.2 and 14.4, specifies that the tag of a type defined using
  "ObjectClassFieldType" is indeterminate if it is a type field, a variable-type value field, or a variable-type value set field. This
  type is subsequently defined to be an ASN.1 type, and the complete encoding is then identical to that of a value of the assigned
  type (including the identifier octets).

  8.1.3     Length octets
  8.1.3.1   Two forms of length octets are specified. These are:
            a)   the definite form (see 8.1.3.3); and
            b)   the indefinite form (see 8.1.3.6).
  8.1.3.2   A sender shall:

             a)   use the definite form (see 8.1.3.3) if the encoding is primitive;
             b)   use either the definite form (see 8.1.3.3) or the indefinite form (see 8.1.3.6), a sender's option, if the encoding
                  is constructed and all immediately available;
             c)   use the indefinite form (see 8.1.3.6) if the encoding is constructed and is not all immediately available.
  8.1.3.3 For the definite form, the length octets shall consist of one or more octets, and shall represent the number of octets
  in the contents octets using either the short form (see 8.1.3.4) or the long form (see 8.1.3.5) as a sender's option.
      NOTE – The short form can only be used if the number of octets in the contents octets is less than or equal to 127.

  8.1.3.4 In the short form, the length octets shall consist of a single octet in which bit 8 is zero and bits 7 to 1 encode the
  number of octets in the contents octets (which may be zero), as an unsigned binary integer with bit 7 as the most significant
  bit.

  EXAMPLE
             L = 38 can be encoded as 001001102
  8.1.3.5 In the long form, the length octets shall consist of an initial octet and one or more subsequent octets. The initial
  octet shall be encoded as follows:
             a)   bit 8 shall be one;
             b)   bits 7 to 1 shall encode the number of subsequent octets in the length octets, as an unsigned binary integer with
                  bit 7 as the most significant bit;
             c)   the value 111111112 shall not be used.
                      NOTE 1 – This restriction is introduced for possible future extension.

  Bits 8 to 1 of the first subsequent octet, followed by bits 8 to 1 of the second subsequent octet, followed in turn by bits 8 to 1
  of each further octet up to and including the last subsequent octet, shall be the encoding of an unsigned binary integer equal
  to the number of octets in the contents octets, with bit 8 of the first subsequent octet as the most significant bit.

  EXAMPLE
             L = 201 can be encoded as:
                                                         100000012
                                                         110010012
      NOTE 2 – In the long form, it is a sender's option whether to use more length octets than the minimum necessary.

  8.1.3.6 For the indefinite form, the length octets indicate that the contents octets are terminated by end-of-contents octets
  (see 8.1.5), and shall consist of a single octet.
  8.1.3.6.1 The single octet shall have bit 8 set to one, and bits 7 to 1 set to zero.
  8.1.3.6.2 If this form of length is used, then end-of-contents octets (see 8.1.5) shall be present in the encoding following the
  contents octets.

  8.1.4      Contents octets
  The contents octets shall consist of zero, one or more octets, and shall encode the data value as specified in subsequent clauses.
      NOTE – The contents octets depend on the type of the data value; subsequent clauses follow the same sequence as the definition of
      types in ASN.1.

  8.1.5      End-of-contents octets
  The end-of-contents octets shall be present if the length is encoded as specified in 8.1.3.6, otherwise they shall not be present.
  The end-of-contents octets shall consist of two zero octets.
      NOTE – The end-of-contents octets can be considered as the encoding of a value whose tag is universal class, whose form is primitive,
      whose number of the tag is zero, and whose contents are absent, thus:

                                           End-of-contents                    Length             Contents

                                                 0016                          0016               Absent
-/
