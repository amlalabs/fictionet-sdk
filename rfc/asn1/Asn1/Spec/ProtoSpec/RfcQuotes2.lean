/-! Verbatim standards quotes and overview extracted from `Asn1/Spec/ProtoSpec.lean` (part 2 of 3). -/

/- RFC text (verbatim):
X.690 11.8:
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
-/

/- RFC text (verbatim):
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
-/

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

/- States no RFC rule: the decoded values of the types in scope; what each value is follows from the type, stated by PrimDecodes and Enc. -/

/- RFC text (verbatim):
X.680 51.5:
  51.5      Size constraint
  51.5.1    The "SizeConstraint" notation shall be:
                 SizeConstraint ::= SIZE Constraint
  51.5.2 A "SizeConstraint" can only be applied to bit string types, octet string types, character string types, set-of
  types or sequence-of types.

  51.5.3 The "Constraint" specifies the permitted integer values for the length of the specified values, and takes the
  form of any constraint which can be applied to the following parent type:
              INTEGER (0 .. MAX)

  The "Constraint" shall use the "SubtypeConstraint" alternative of "ConstraintSpec".
  51.5.4      The unit of measure depends on the parent type, as follows:
              Type                             Unit of measure
              bit string                       bit
              octet string                     octet
              character string                 character
              set-of                           component value
              sequence-of                      component value
       NOTE – The count of the number of characters specified in this subclause for determining the size of a character string value
       shall be clearly distinguished from a count of octets. The count of characters shall be interpreted according to the definition of the
       collection of characters used in the type, in particular, in relation to references to the standards, tables or registration numbers in a
       register which can appear in such a definition.
-/

/- RFC text (verbatim):
X.680 51.5:
  51.5      Size constraint
  51.5.1    The "SizeConstraint" notation shall be:
                 SizeConstraint ::= SIZE Constraint
  51.5.2 A "SizeConstraint" can only be applied to bit string types, octet string types, character string types, set-of
  types or sequence-of types.

  51.5.3 The "Constraint" specifies the permitted integer values for the length of the specified values, and takes the
  form of any constraint which can be applied to the following parent type:
              INTEGER (0 .. MAX)

  The "Constraint" shall use the "SubtypeConstraint" alternative of "ConstraintSpec".
  51.5.4      The unit of measure depends on the parent type, as follows:
              Type                             Unit of measure
              bit string                       bit
              octet string                     octet
              character string                 character
              set-of                           component value
              sequence-of                      component value
       NOTE – The count of the number of characters specified in this subclause for determining the size of a character string value
       shall be clearly distinguished from a count of octets. The count of characters shall be interpreted according to the definition of the
       collection of characters used in the type, in particular, in relation to references to the standards, tables or registration numbers in a
       register which can appear in such a definition.
-/

/- RFC text (verbatim):
X.680 51.5:
  51.5      Size constraint
  51.5.1    The "SizeConstraint" notation shall be:
                 SizeConstraint ::= SIZE Constraint
  51.5.2 A "SizeConstraint" can only be applied to bit string types, octet string types, character string types, set-of
  types or sequence-of types.

  51.5.3 The "Constraint" specifies the permitted integer values for the length of the specified values, and takes the
  form of any constraint which can be applied to the following parent type:
              INTEGER (0 .. MAX)

  The "Constraint" shall use the "SubtypeConstraint" alternative of "ConstraintSpec".
  51.5.4      The unit of measure depends on the parent type, as follows:
              Type                             Unit of measure
              bit string                       bit
              octet string                     octet
              character string                 character
              set-of                           component value
              sequence-of                      component value
       NOTE – The count of the number of characters specified in this subclause for determining the size of a character string value
       shall be clearly distinguished from a count of octets. The count of characters shall be interpreted according to the definition of the
       collection of characters used in the type, in particular, in relation to references to the standards, tables or registration numbers in a
       register which can appear in such a definition.
-/

/- RFC text (verbatim):
X.690 8.14.2:
  8.14.2 The encoding of a tagged value shall be derived from the complete encoding of the corresponding data value of the
  type appearing in the "TaggedType" notation (called the base encoding) as specified in 8.14.3 and 8.14.4.

X.690 8.14.3:
  8.14.3 If implicit tagging (see Rec. ITU-T X.680 | ISO/IEC 8824-1, 31.2.7) was not used in the definition of the type, the
  encoding shall be constructed and the contents octets shall be the complete base encoding.

X.690 8.14.4:
  8.14.4    If implicit tagging was used in the definition of the type, then:
            a)     the encoding shall be constructed if the base encoding is constructed, and shall be primitive otherwise; and
            b)     the contents octets shall be the same as the contents octets of the base encoding.
  EXAMPLE
  With ASN.1 type definitions (in an explicit tagging environment) of:
  Type1 ::= VisibleString
  Type2 ::= [APPLICATION 3] IMPLICIT Type1
  Type3 ::= [2] Type2
  Type4 ::= [APPLICATION 7] IMPLICIT Type3
  Type5 ::= [2] IMPLICIT Type2

  a value of:
  "Jones"

  is encoded as follows:
            For Type1:
            VisibleString       Length         Contents
            1A16                0516           4A6F6E657316
            For Type2:
            [Application 3]     Length         Contents
            4316                0516           4A6F6E657316
            For Type3:
            [2]                 Length         Contents
            A216                0716
                                               [APPLICATION 3] Length              Contents
                                               4316            0516                4A6F6E657316
            For Type4:
            [Application 7]     Length         Contents
            6716                0716
                                               [APPLICATION 3] Length              Contents
                                               4316            0516                4A6F6E657316
            For Type5:
            [2]                 Length         Contents
            8216                0516           4A6F6E657316
-/

/- RFC text (verbatim):
X.680 25.1:
  25.1     The notation for defining a sequence type (see 3.8.67) shall be the "SequenceType":
                SequenceType ::=
                    SEQUENCE "{" "}"
                |   SEQUENCE "{" ExtensionAndException OptionalExtensionMarker "}"
                |   SEQUENCE "{" ComponentTypeLists "}"

                ExtensionAndException ::= "..." | "..." ExceptionSpec
                OptionalExtensionMarker ::= "," "..." | empty
                ComponentTypeLists ::=
                   RootComponentTypeList
                   |   RootComponentTypeList "," ExtensionAndException ExtensionAdditions
                       OptionalExtensionMarker
                |  RootComponentTypeList "," ExtensionAndException ExtensionAdditions
                       ExtensionEndMarker "," RootComponentTypeList
                   |   ExtensionAndException ExtensionAdditions ExtensionEndMarker ","
                       RootComponentTypeList
                |  ExtensionAndException ExtensionAdditions OptionalExtensionMarker
                RootComponentTypeList ::= ComponentTypeList
                ExtensionEndMarker ::= "," "..."
                ExtensionAdditions ::=
                    "," ExtensionAdditionList
                |   empty
                ExtensionAdditionList ::=
                    ExtensionAddition
                |   ExtensionAdditionList "," ExtensionAddition
                ExtensionAddition ::=
                    ComponentType
                |   ExtensionAdditionGroup
                ExtensionAdditionGroup ::= "[[" VersionNumber ComponentTypeList "]]"
                VersionNumber ::= empty | number ":"
                ComponentTypeList ::=
                   ComponentType
                |  ComponentTypeList "," ComponentType
                ComponentType ::=
                   NamedType
                |  NamedType OPTIONAL
                |  NamedType DEFAULT Value
                |  COMPONENTS OF Type
-/

/- States no RFC rule: the ASN.1 types in scope, as written in a module; their encodings are stated by Enc. -/

/- RFC text (verbatim):
X.690 8.9.2:
  8.9.2    The contents octets shall consist of the complete encoding of one data value from each of the types listed in the
  ASN.1 definition of the sequence type, in the order of their appearance in the definition, unless the type was referenced with
  the keyword OPTIONAL or the keyword DEFAULT.

X.690 8.9.3:
  8.9.3        The encoding of a data value may, but need not, be present for a type which was referenced with the keyword
  OPTIONAL or the keyword DEFAULT. If present, it shall appear in the encoding at the point corresponding to the appearance
  of the type in the ASN.1 definition.
  EXAMPLE
  If of type:
  SEQUENCE {name           IA5String,        ok   BOOLEAN}

  the value:
  {name     "Smith",        ok    TRUE}

  can be encoded as:
               Sequence       Length         Contents
               3016           0A16
                                             IA5String       Length        Contents
                                             1616            0516          "Smith"
                                             Boolean         Length        Contents
                                             0116            0116          FF16

X.680 25:
  25       Notation for sequence types
  25.1     The notation for defining a sequence type (see 3.8.67) shall be the "SequenceType":
                SequenceType ::=
                    SEQUENCE "{" "}"
                |   SEQUENCE "{" ExtensionAndException OptionalExtensionMarker "}"
                |   SEQUENCE "{" ComponentTypeLists "}"

                ExtensionAndException ::= "..." | "..." ExceptionSpec
                OptionalExtensionMarker ::= "," "..." | empty
                ComponentTypeLists ::=
                   RootComponentTypeList
                   |   RootComponentTypeList "," ExtensionAndException ExtensionAdditions
                       OptionalExtensionMarker
                |  RootComponentTypeList "," ExtensionAndException ExtensionAdditions
                       ExtensionEndMarker "," RootComponentTypeList
                   |   ExtensionAndException ExtensionAdditions ExtensionEndMarker ","
                       RootComponentTypeList
                |  ExtensionAndException ExtensionAdditions OptionalExtensionMarker
                RootComponentTypeList ::= ComponentTypeList
                ExtensionEndMarker ::= "," "..."
                ExtensionAdditions ::=
                    "," ExtensionAdditionList
                |   empty
                ExtensionAdditionList ::=
                    ExtensionAddition
                |   ExtensionAdditionList "," ExtensionAddition
                ExtensionAddition ::=
                    ComponentType
                |   ExtensionAdditionGroup
                ExtensionAdditionGroup ::= "[[" VersionNumber ComponentTypeList "]]"
                VersionNumber ::= empty | number ":"
                ComponentTypeList ::=
                   ComponentType
                |  ComponentTypeList "," ComponentType
                ComponentType ::=
                   NamedType
                |  NamedType OPTIONAL
                |  NamedType DEFAULT Value
                |  COMPONENTS OF Type

  25.2     For the purposes of the following clauses, a "PrefixedType" is defined to be a textually tagged type if either:
           a)   the "PrefixedType" is a "TaggedType"; or
           b)   the "Type" in the "PrefixedType" is a textually tagged type.

  25.3      When the "ComponentTypeLists" production occurs within the definition of a module for which automatic
  tagging is selected (see 13.3), and none of the occurrences of "NamedType" in any of the first three alternatives for
  "ComponentType" is a textually tagged type (see 25.2), then the automatic tagging transformation is selected for the
  entire "ComponentTypeLists", otherwise it is not.
       NOTE 1 – The use of the "TaggedType" notation within the definition of the list of components for a sequence type gives control
       of tags to the specifier, as opposed to automatic assignment by the automatic tagging mechanism. Therefore, in the following
       case:
              T ::= SEQUENCE { a INTEGER, b [1] BOOLEAN, c OCTET STRING }
       no automatic tagging is applied to the list of components a, b, c, even if this definition of sequence type T occurs within a module
       for which automatic tagging is selected.
       NOTE 2 – Only those occurrences of the "ComponentTypeLists" production appearing within a module where automatic tagging
       is selected are candidates for transformation by automatic tagging.

  25.4       The decision to apply the automatic tagging transformation is taken individually for each occurrence of
  "ComponentTypeLists" and prior to the COMPONENTS OF transformation specified by 25.5. However, as specified
  in 25.8 to 25.10, the automatic tagging transformation (if applied) is applied after the COMPONENTS OF transformation.
       NOTE – The effect of this is that the application of automatic tags is suppressed by tags textually present in the
       "ComponentTypeLists", but not by tags present in the "Type" following COMPONENTS OF.

  25.5      "Type" in the "COMPONENTS OF Type" notation shall be a sequence type. The "COMPONENTS OF Type"
  notation shall be used to define the inclusion, at this point in the list of components, of all the component types (of
  which there shall be at least one) of the referenced type, except for any extension marker and extension additions that
  may be present in the "Type". (Only the "RootComponentTypeList" of the "Type" in the "COMPONENTS OF Type" is
  included; extension markers and extension additions, if any, are ignored by the "COMPONENTS OF Type" notation.) Any
  subtype constraint applied to the referenced type is ignored by this transformation.
       NOTE – This transformation is logically completed prior to the satisfaction of the requirements in the following subclauses.

  25.6      The following subclauses each identify a series of occurrences of "ComponentType" in either the root or the
  extension additions or both. The rule of 25.6.1 shall apply to all such series.
  25.6.1  Where there are one or more consecutive occurrences of "ComponentType" that are all marked OPTIONAL or
  DEFAULT, the tags of those "ComponentType"s and of any immediately following component type in the series shall be
  distinct (see 31.2). If automatic tagging was selected, the requirement that tags be distinct applies only after automatic
  tagging has been performed, and will always be satisfied.
  25.6.2      Subclause 25.6.1 shall apply to the series of "ComponentType"s in the root.
  25.6.3 Subclause 25.6.1 shall apply to the complete series of "ComponentType"s in the root or in the extension
  additions, in the textual order of their occurrence in the type definition (ignoring all version brackets and ellipsis
  notation). (See also 52.7.)
  25.7      When the third or fourth alternative of "ComponentTypeLists" is used, all "ComponentType"s in extension
  additions shall have tags which are distinct from the tags of the textually following "ComponentType"s up to and
  including the first such "ComponentType" that is not marked OPTIONAL or DEFAULT in the trailing
  "RootComponentTypeList", if any. (See also 52.7.)
  25.8     The automatic tagging transformation of an occurrence of "ComponentTypeLists" is logically performed after
  the transformation specified by 25.5, but only if 25.3 determines that it shall apply to that occurrence of
  "ComponentTypeLists". Automatic tagging transformation impacts each "ComponentType" of the
  "ComponentTypeLists" by replacing the "Type" originally in the "NamedType" production with a replacement
  "TaggedType" occurrence specified in 25.10.
  25.9   If automatic tagging is in effect and the "ComponentType"s in the extension root have no tags, then no
  "ComponentType" within the "ExtensionAdditionList" shall be a textually tagged type.
  25.10       If automatic tagging is in effect, the replacement "TaggedType" is specified as follows:
              a)   the replacement "TaggedType" notation uses the "Tag Type" alternative;
              b)   the "Class" of the replacement "TaggedType" is empty (i.e., tagging is context-specific);
              c)   the "ClassNumber" in the replacement "TaggedType" is tag value zero for the first "ComponentType" in
                   the "RootComponentTypeList", one for the second, and so on, proceeding with increasing tag numbers;
              d)   the "ClassNumber" in the replacement "TaggedType" of the first "ComponentType" in the
                   "ExtensionAdditionList" is zero if the "RootComponentTypeList" is missing, else it is one greater than
                   the largest "ClassNumber" in the "RootComponentTypeList", with the next "ComponentType" in the
                   "ExtensionAdditionList" having a "ClassNumber" one greater than the first, and so on, proceeding with
                   increasing tag numbers;

            e)   the "Type" in the replacement "TaggedType" is the original "Type" being replaced.
     NOTE 1 – The rules governing specification of implicit tagging or explicit tagging for replacement "TaggedType"s are provided
     by 31.2.7. Automatic tagging is always implicit tagging unless the "Type" is a choice type or an open type notation, or a
     "DummyReference" (see Rec. ITU-T X.683 | ISO/IEC 8824-4, 8.3), in which case it is explicit tagging.
     NOTE 2 – Once 25.8 is satisfied, the tags of the components are completely determined, and are not modified even when the
     sequence type is referenced in the definition of a component within another "ComponentTypeLists" for which automatic tagging
     transformation applies. Thus, in the following case:
            T ::= SEQUENCE { a         Ta,    b     Tb,   c    Tc }
            E ::= SEQUENCE { f1        E1,    f2    T,    f3   E3 }
     automatic tagging applied to the components of E never affects the tags attached to components a, b and c of T, whatever the
     tagging environment of T. If T is defined in an automatic tagging environment and E is not in an automatic tagging environment,
     automatic tagging is still applied to components a, b and c of T.
     NOTE 3 – When a sequence type appears as the "Type" in "COMPONENTS OF Type", each occurrence of "ComponentType" in it
     is duplicated by the application of 25.5 prior to the possible application of automatic tagging to the referencing sequence type.
     Thus, in the following case:
            T ::= SEQUENCE { a        Ta,    b    SEQUENCE { b1     T1,   b2    T2,   b3   T3},    c Tc }
            W ::= SEQUENCE { x        Wx,    COMPONENTS OF      T, y    Wy }
     the tags of a, b, and c within T need not be the same as the tags of a, b, and c within W if W has been defined in an automatic
     tagging environment, but the tags of b1, b2 and b3 are the same in both T and W. In other words, the automatic tagging
     transformation is only applied once to a given "ComponentTypeLists".
     NOTE 4 – Subtyping has no impact on automatic tagging.
     NOTE 5 – When automatic tagging is in place, insertion of new components at any location other than the extension insertion
     point (see 3.8.35) may result in changes to other components due to the side effect of modifying the tags thus causing
     interworking problems with an older version of the specification.

  25.11     If OPTIONAL or DEFAULT are present, the corresponding value may be omitted from a value of the new type.
  25.12    If DEFAULT occurs, the omission of a value for that type shall be exactly equivalent to the insertion of the
  value defined by "Value", which shall be a value notation for a value of the type defined by "Type" in the
  "NamedType" production sequence.
  25.13     The value corresponding to an "ExtensionAdditionGroup" (all components together) is optional. However, if
  such a value is present, then the value corresponding to the components within the bracketed "ComponentTypeList" that
  are not marked OPTIONAL or DEFAULT shall be present.
  25.14     The "identifier"s in all "NamedType" production sequences of the "ComponentTypeLists" (together with
  those obtained by expansion of COMPONENTS OF) shall all be distinct.
  25.15     A value for a given extension addition type shall not be specified unless there are values specified for all
  extension addition types not marked OPTIONAL or DEFAULT that lie logically between the extension addition type and
  the extension root.
     NOTE 1 – Where the type has grown from the extension root (version 1) through version 2 to version 3 by the addition of
     extension additions, the presence in an encoding of any addition from version 3 requires the presence of an encoding of all
     additions in version 2 that are not marked OPTIONAL or DEFAULT.
     NOTE 2 – "ComponentType"s that are extension additions but not contained within an "ExtensionAdditionGroup" should always
     be encoded if they are not marked OPTIONAL or DEFAULT, except when the abstract value is being relayed from a sender that is
     using an earlier version of the abstract syntax in which the "ComponentType" is not defined.
     NOTE 3 – Use of the "ExtensionAdditionGroup" production is recommended because:
             a)    it can result in more compact encodings depending on the encoding rules (e.g., PER);
             b) the syntax is more precise in that it clearly indicates that a value of a type defined in the "ExtensionAdditionList"
                  and not marked OPTIONAL or DEFAULT should always be present in an encoding if the extension addition group in
                  which it is defined is encoded (compare with Note 1);
             c)    the syntax makes it clear which types in an "ExtensionAdditionList" must as a group be supported by an
             application.

  25.16     A "VersionNumber" shall be used only if all "ExtensionAdditions"s and "ExtensionAdditionAlternatives",
  within the module are "ExtensionAdditionGroup"s or "ExtensionAdditionAlternativesGroup"s with "VersionNumber"s.
  The "number" in each "VersionNumber" of an "ExtensionAdditionGroup" shall be greater than or equal to two, and
  shall be greater than the "number" in any preceding "ExtensionAdditionGroup" within an insertion point.
     NOTE 1 – The convention used here is that the specification with no extension addition groups is version 1, thus the first added
     extension addition group will have a number greater than or equal to 2. Where a single "ExtensionAddition" is needed for an
     "ExtensionAdditions", an "ExtensionAdditionGroup" can be used with a single "ExtensionAddition".
     NOTE 2 – The restrictions on use of "VersionNumber" apply only within a single module and impose no constraints on imported
     types.

  25.17     All sequence types have a tag which is universal class, number 16.

       NOTE – Sequence-of types have the same tag as sequence types (see 26.2).

  25.18  The notation for defining a value of a sequence type shall be "SequenceValue", or when used as an
  "XMLValue", "XMLSequenceValue". These productions are:
                   SequenceValue ::=
                       "{" ComponentValueList "}"
                   |   "{" "}"
                   ComponentValueList ::=
                      NamedValue
                   |  ComponentValueList "," NamedValue
                   XMLSequenceValue ::=
                     XMLComponentValueList
                   | empty
                   XMLComponentValueList ::=
                     XMLNamedValue
                   | XMLComponentValueList XMLNamedValue
  25.19      The "{" "}" or "empty" notation shall only be used if:
             a)    all "ComponentType" sequences in the "SequenceType" are marked DEFAULT or OPTIONAL, and all
                   values are omitted; or
             b)    the type notation was SEQUENCE{}.
  25.20    There shall be one "NamedValue" or "XMLNamedValue" for each "NamedType" in the "SequenceType"
  which is not marked OPTIONAL or DEFAULT, and the values shall be in the same order as the corresponding
  "NamedType" sequences.

X.690 8.15:
  8.15      Encoding of an open type
  The value of an open type is also a value of some (other) ASN.1 type. The encoding of such a value shall be the complete
  encoding herein specified for the value considered as being of that other type.
-/

/- RFC text (verbatim):
X.680 8.4 Table 1:
  8.4        Table 1 summarizes the assignment of tags in the universal class which are specified in this Recommendation
  | International Standard.
-/

/- RFC text (verbatim):
X.680 8.4:
  8.4        Table 1 summarizes the assignment of tags in the universal class which are specified in this Recommendation
  | International Standard.
-/

/- RFC text (verbatim):
X.680 8.4 Table 1:
  8.4        Table 1 summarizes the assignment of tags in the universal class which are specified in this Recommendation
  | International Standard.
-/

/- States no RFC rule: the primitive kind of a schema. -/

/- RFC text (verbatim):
X.690 8.3.1:
  8.3.1        The encoding of an integer value shall be primitive. The contents octets shall consist of one or more octets.

X.690 8.3.2:
  8.3.2      If the contents octets of an integer value encoding consist of more than one octet, then the bits of the first octet and
  bit 8 of the second octet:
               a)    shall not all be ones; and
               b)    shall not all be zero.
                    NOTE – These rules ensure that an integer value is always encoded in the smallest possible number of octets.
-/

/- RFC text (verbatim):
X.690 8.3.3:
  8.3.3      The contents octets shall be a two's complement binary number equal to the integer value, and consisting of bits 8
  to 1 of the first octet, followed by bits 8 to 1 of the second octet, followed by bits 8 to 1 of each octet in turn up to and including
  the last octet of the contents octets.
        NOTE – The value of a two's complement binary number is derived by numbering the bits in the contents octets, starting with bit 1 of
        the last octet as bit zero and ending the numbering with bit 8 of the first octet. Each bit is assigned a numerical value of 2N, where N is
        its position in the above numbering sequence. The value of the two's complement binary number is obtained by summing the numerical
        values assigned to each bit for those bits which are set to one, excluding bit 8 of the first octet, and then reducing this v alue by the
        numerical value assigned to bit 8 of the first octet if that bit is set to one.
-/

/- States no RFC rule: the bits of an octet, bit 8 first. -/

/- RFC text (verbatim):
X.690 8.6.2:
  8.6.2        The contents octets for the primitive encoding shall contain an initial octet followed by zero, one or more subsequent
  octets.

X.690 11.2:
  11.2        Unused bits
  11.2.1      Each unused bit in the final octet of the encoding of a bit string value shall be set to zero.
  11.2.2 Where Rec. ITU-T X.680 | ISO/IEC 8824-1, 22.7, applies, the bitstring shall have all trailing 0 bits removed before
  it is encoded.
       NOTE 1 – In the case where a size constraint has been applied, the abstract value delivered by a decoder to the application will be one
       of those satisfying the size constraint and differing from the transmitted value only in the number of trailing 0 bits.
       NOTE 2 – If a bitstring value has no 1 bits, then an encoder shall encode the value with a length of 1 and an initial octet set to 0.
-/

/- RFC text (verbatim):
X.690 8.19.2:
  8.19.2 The contents octets shall be an (ordered) list of encodings of subidentifiers (see 8.19.3 and 8.19.4) concatenated
  together.
  Each subidentifier is represented as a series of (one or more) octets. Bit 8 of each octet indicates whether it is the last in the
  series: bit 8 of the last octet is zero; bit 8 of each preceding octet is one. Bits 7 to 1 of the octets in the series collectively
  encode the subidentifier. Conceptually, these groups of bits are concatenated to form an unsigned binary number whose most
  significant bit is bit 7 of the first octet and whose least significant bit is bit 1 of the last octet. The subidentifier shall be
  encoded in the fewest possible octets, that is, the leading octet of the subidentifier shall not have the value 80 16.
-/

/- RFC text (verbatim):
X.690 8.19.4:
  8.19.4 The numerical value of the first subidentifier is derived from the values of the first two object identifier components
  in the object identifier value being encoded, using the formula:

                                                                 (X*40) + Y
  where X is the value of the first object identifier component and Y is the value of the second object identifier component.
       NOTE – This packing of the first two object identifier components recognizes that only three values are allocated from the root node,
       and at most 39 subsequent values from nodes reached by X = 0 and X = 1.

X.680 32:
  32         Notation for the object identifier type
  32.1       The object identifier type (see 3.8.54) shall be referenced by the notation "ObjectIdentifierType":
                   ObjectIdentifierType ::=
                        OBJECT IDENTIFIER

  32.2       This type has a tag which is universal class, number 6.
  32.3  The value notation for an object identifier shall be "ObjectIdentifierValue", or when used as an "XMLValue",
  "XMLObjectIdentifierValue". These productions are:
                   ObjectIdentifierValue ::=
                       "{" ObjIdComponentsList "}"
                   |   "{" DefinedValue ObjIdComponentsList "}"
                   ObjIdComponentsList ::=
                       ObjIdComponents
                   |   ObjIdComponents ObjIdComponentsList
                   ObjIdComponents ::=
                       NameForm
                   |   NumberForm
                   |   NameAndNumberForm
                   |   DefinedValue
                   NameForm ::= identifier
                   NumberForm ::= number | DefinedValue
                   NameAndNumberForm ::=
                      identifier "(" NumberForm ")"
                   XMLObjectIdentifierValue ::=
                     XMLObjIdComponentList
                   XMLObjIdComponentList ::=
                     XMLObjIdComponent
                   | XMLObjIdComponent & "." & XMLObjIdComponentList
                   XMLObjIdComponent ::=
                     NameForm
                   | XMLNumberForm
                   | XMLNameAndNumberForm

                   XMLNumberForm ::= number
                   XMLNameAndNumberForm ::=
                     identifier & "(" & XMLNumberForm & ")"
  32.4      The "valuereference" in "DefinedValue" of "NumberForm" shall be of type integer, and assigned a non-
  negative value.
  32.5       The "valuereference" in "DefinedValue" of "ObjectIdentifierValue" shall be of type object identifier.
  32.6      The "DefinedValue" of "ObjIdComponents" shall be of type relative object identifier, and shall identify an
  ordered set of arcs from some starting node in the object identifier tree to some later node in the object identifier tree.
  The starting node is identified by the earlier "ObjIdComponents"s, and later "ObjIdComponents"s (if any) identify arcs
  from the later node. The starting node is required to be neither the root, nor a node immediately beneath the root.
     NOTE – A relative object identifier value has to be associated with a specific object identifier value so as to unambiguously
     identify an object. Object identifier values are required (see 32.11) to have at least two components. This is why there is a
     restriction on the starting node.

  32.7       The "NameForm" shall be used only for those object identifier components whose numeric value and
  identifier are specified in Rec. ITU-T X.660 | ISO/IEC 9834-1, Annex A (see also Annex F of this Recommendation |
  International Standard), and shall be one of the identifiers specified in Rec. ITU-T X.660 | ISO/IEC 9834-1, Annexes A
  to C.
     NOTE – Where the "NameForm" is allowed, the use of the "NameAndNumberForm" instead has been recommended in some
     circumstances by Rec. ITU-T X.660 | ISO/IEC 9834-1, A.1.2.

  32.8      Where Rec. ITU-T X.660 | ISO/IEC 9834-1 specifies synonymous identifiers, synonyms may be used under
  conditions established when the synonym was registered in accordance with Rec. ITU-T X.660 | ISO/IEC 9834-1.
  Where the same name is both an identifier specified in Rec. ITU-T X.660 | ISO/IEC 9834-1 and an ASN.1 value
  reference within the module containing the "NameForm", the name within the object identifier value shall be treated as
  an Rec. ITU-T X.660 | ISO/IEC 9834-1 identifier.
  32.9      The "number" in the "NumberForm" and "XMLNumberForm" shall be the numeric value assigned to the
  object identifier component.
  32.10    There is flexibility in the "identifier"s that can be used in the "NameAndNumberForm" and
  "XMLNameAndNumberForm" beneath the three top-level arcs. These identifiers are not included in encodings, and
  may change over time. This is in recognition that the names of organizations can change. Identifiers for arcs should
  normally be agreed between the Registration Authority responsible for the node above an arc, and the Registration
  Authority to which responsibility for subsequent arcs has been assigned.
     NOTE – The Registration Authorities responsible for arcs beneath the three top-level arcs are identified in Rec. ITU-T X.660 |
     ISO/IEC 9834-1.

  32.11      The semantics associated with an object identifier value are specified in Rec. ITU-T X.660 | ISO/IEC 9834-1.
     NOTE – Rec. ITU-T X.660 | ISO/IEC 9834-1 requires that an object identifier value shall contain at least two arcs.

  32.12     The significant part of the object identifier component is the "NameForm" or "NumberForm" or
  "XMLNumberForm" which it reduces to, and which provides the numeric value for the object identifier component.
  Except for the arcs specified in Rec. ITU-T X.660 | ISO/IEC 9834-1, Annexes A to C (see also Annex F of this
  Recommendation | International Standard), the numeric value of the object identifier component is always present in an
  instance of object identifier value notation.
  32.13      Where the "ObjectIdentifierValue" includes a "DefinedValue" for an object identifier value, the list of object
  identifier components to which it refers is prefixed to the components explicitly present in the value.
     NOTE – Rec. ITU-T X.660 | ISO/IEC 9834-1 recommends that whenever an object identifier value is assigned to identify an
     object, an object descriptor value is also assigned.

  EXAMPLES
  With identifiers assigned as specified in Rec. ITU-T X.660 | ISO/IEC 9834-1, the values:
  { iso standard 8571 application-context (1) }
  and
  { 1 0 8571 1 }

  would each identify an object, application-context, defined in ISO 8571, as would
  iso.standard.8571.application-context(1)

  and

  1.0.8571.1

  in an "XMLObjectIdentifierValue".
  With the following additional definition:
  ftam OBJECT IDENTIFIER ::= { iso standard 8571 }

  the following value is equivalent to those above:
  { ftam application-context(1) }
-/

/- RFC text (verbatim):
X.690 8.19.2:
  8.19.2 The contents octets shall be an (ordered) list of encodings of subidentifiers (see 8.19.3 and 8.19.4) concatenated
  together.
  Each subidentifier is represented as a series of (one or more) octets. Bit 8 of each octet indicates whether it is the last in the
  series: bit 8 of the last octet is zero; bit 8 of each preceding octet is one. Bits 7 to 1 of the octets in the series collectively
  encode the subidentifier. Conceptually, these groups of bits are concatenated to form an unsigned binary number whose most
  significant bit is bit 7 of the first octet and whose least significant bit is bit 1 of the last octet. The subidentifier shall be
  encoded in the fewest possible octets, that is, the leading octet of the subidentifier shall not have the value 80 16.
-/

