/-! Verbatim RFC quotes for `Asn1.Spec.Ber` (part 1). -/

/- RFC text (verbatim):
X.680 8.6:
  8.6          The canonical order for tags is based on the outermost tag of each type and is defined as follows:
               a)   those elements or alternatives with universal class tags shall appear first, followed by those with
                    application class tags, followed by those with context-specific tags, followed by those with private class
                    tags;
               b)   within each class of tags, the elements or alternatives shall appear in ascending order of their tag
                    numbers.

                                       Table 1 – Universal class tag assignments
       UNIVERSAL 0                        Reserved for use by the encoding rules
       UNIVERSAL 1                        Boolean type
       UNIVERSAL 2                        Integer type
       UNIVERSAL 3                        Bitstring type
       UNIVERSAL 4                        Octetstring type
       UNIVERSAL 5                        Null type
       UNIVERSAL 6                        Object identifier type
       UNIVERSAL 7                        Object descriptor type
       UNIVERSAL 8                        External type and Instance-of type
       UNIVERSAL 9                        Real type
       UNIVERSAL 10                       Enumerated type
       UNIVERSAL 11                       Embedded-pdv type
       UNIVERSAL 12                       UTF8String type
       UNIVERSAL 13                       Relative object identifier type
       UNIVERSAL 14                       The time type
       UNIVERSAL 15                       Reserved for future editions of this Recommendation | International Standard
       UNIVERSAL 16                       Sequence and Sequence-of types
       UNIVERSAL 17                       Set and Set-of types
       UNIVERSAL 18-22, 25-30             Character string types
       UNIVERSAL 23-24                    UTCTime and GeneralizedTime
       UNIVERSAL 31-34                    DATE, TIME-OF-DAY, DATE-TIME and DURATION respectively
       UNIVERSAL 35                       OID internationalized resource identifier type
       UNIVERSAL 36                       Relative OID internationalized resource identifier type
       UNIVERSAL 37-...                   Reserved for addenda to this Recommendation | International Standard

X.690 8.1.5:
  8.1.5      End-of-contents octets
  The end-of-contents octets shall be present if the length is encoded as specified in 8.1.3.6, otherwise they shall not be present.
  The end-of-contents octets shall consist of two zero octets.
      NOTE – The end-of-contents octets can be considered as the encoding of a value whose tag is universal class, whose form is primitive,
      whose number of the tag is zero, and whose contents are absent, thus:

                                           End-of-contents                    Length             Contents

                                                 0016                          0016               Absent
-/

/- RFC text (verbatim):
X.690 8.1.3.2:
  8.1.3.2   A sender shall:

             a)   use the definite form (see 8.1.3.3) if the encoding is primitive;
             b)   use either the definite form (see 8.1.3.3) or the indefinite form (see 8.1.3.6), a sender's option, if the encoding
                  is constructed and all immediately available;
             c)   use the indefinite form (see 8.1.3.6) if the encoding is constructed and is not all immediately available.

X.690 8.1.3.4:
  8.1.3.4 In the short form, the length octets shall consist of a single octet in which bit 8 is zero and bits 7 to 1 encode the
  number of octets in the contents octets (which may be zero), as an unsigned binary integer with bit 7 as the most significant
  bit.

  EXAMPLE
             L = 38 can be encoded as 001001102

X.690 8.1.3.5:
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
-/

/- RFC text (verbatim):
X.690 8.1.1.1:
  8.1.1.1      The encoding of a data value shall consist of four components which shall appear in the following order:
               a)   identifier octets (see 8.1.2);
               b)   length octets (see 8.1.3);
               c)   contents octets (see 8.1.4);
               d)   end-of-contents octets (see 8.1.5).

X.690 8.1.3.6:
  8.1.3.6 For the indefinite form, the length octets indicate that the contents octets are terminated by end-of-contents octets
  (see 8.1.5), and shall consist of a single octet.

X.690 8.1.5:
  8.1.5      End-of-contents octets
  The end-of-contents octets shall be present if the length is encoded as specified in 8.1.3.6, otherwise they shall not be present.
  The end-of-contents octets shall consist of two zero octets.
      NOTE – The end-of-contents octets can be considered as the encoding of a value whose tag is universal class, whose form is primitive,
      whose number of the tag is zero, and whose contents are absent, thus:

                                           End-of-contents                    Length             Contents

                                                 0016                          0016               Absent
-/

/- RFC text (verbatim):
X.690 8.9.2:
  8.9.2    The contents octets shall consist of the complete encoding of one data value from each of the types listed in the
  ASN.1 definition of the sequence type, in the order of their appearance in the definition, unless the type was referenced with
  the keyword OPTIONAL or the keyword DEFAULT.

X.690 8.10.2:
  8.10.2 The contents octets shall consist of zero, one or more complete encodings of data values from the type listed in the
  ASN.1 definition.
-/

/- RFC text (verbatim):
X.690 7.3:
  7.3     Alternative encodings are permitted by the basic encoding rules as a sender's option. Receivers who claim
  conformance to the basic encoding rules shall support all alternatives.
        NOTE – Examples of such alternative encodings appear in 8.1.3.2 b) and Table 3.

X.690 7.4:
  7.4          No alternative encodings are permitted by the Canonical Encoding Rules or Distinguished Encoding Rules.
-/

/- RFC text (verbatim):
X.690 8.1.1.1:
  8.1.1.1      The encoding of a data value shall consist of four components which shall appear in the following order:
               a)   identifier octets (see 8.1.2);
               b)   length octets (see 8.1.3);
               c)   contents octets (see 8.1.4);
               d)   end-of-contents octets (see 8.1.5).

X.690 10.1:
  10.1      Length forms
  The definite form of length encoding shall be used, encoded in the minimum number of octets. [Contrast with 8.1.3.2 b).]

X.690 7.3:
  7.3     Alternative encodings are permitted by the basic encoding rules as a sender's option. Receivers who claim
  conformance to the basic encoding rules shall support all alternatives.
        NOTE – Examples of such alternative encodings appear in 8.1.3.2 b) and Table 3.

X.690 7.4:
  7.4          No alternative encodings are permitted by the Canonical Encoding Rules or Distinguished Encoding Rules.
-/

/- RFC text (verbatim):
X.690 8.3.1:
  8.3.1        The encoding of an integer value shall be primitive. The contents octets shall consist of one or more octets.

X.690 8.3.2:
  8.3.2      If the contents octets of an integer value encoding consist of more than one octet, then the bits of the first octet and
  bit 8 of the second octet:
               a)    shall not all be ones; and
               b)    shall not all be zero.
                    NOTE – These rules ensure that an integer value is always encoded in the smallest possible number of octets.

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

/- RFC text (verbatim):
X.680 8.4 Table 1:
  8.4        Table 1 summarizes the assignment of tags in the universal class which are specified in this Recommendation
  | International Standard.

X.690 8.3.1:
  8.3.1        The encoding of an integer value shall be primitive. The contents octets shall consist of one or more octets.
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
-/

/- RFC text (verbatim):
X.690 8.19.1:
  8.19.1      The encoding of an object identifier value shall be primitive.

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
X.690 8.19.2:
  8.19.2 The contents octets shall be an (ordered) list of encodings of subidentifiers (see 8.19.3 and 8.19.4) concatenated
  together.
  Each subidentifier is represented as a series of (one or more) octets. Bit 8 of each octet indicates whether it is the last in the
  series: bit 8 of the last octet is zero; bit 8 of each preceding octet is one. Bits 7 to 1 of the octets in the series collectively
  encode the subidentifier. Conceptually, these groups of bits are concatenated to form an unsigned binary number whose most
  significant bit is bit 7 of the first octet and whose least significant bit is bit 1 of the last octet. The subidentifier shall be
  encoded in the fewest possible octets, that is, the leading octet of the subidentifier shall not have the value 80 16.

X.690 8.19.4:
  8.19.4 The numerical value of the first subidentifier is derived from the values of the first two object identifier components
  in the object identifier value being encoded, using the formula:

                                                                 (X*40) + Y
  where X is the value of the first object identifier component and Y is the value of the second object identifier component.
       NOTE – This packing of the first two object identifier components recognizes that only three values are allocated from the root node,
       and at most 39 subsequent values from nodes reached by X = 0 and X = 1.
-/

/- RFC text (verbatim):
X.690 8.8.1:
  8.8.1        The encoding of a null value shall be primitive.

X.690 8.8.2:
  8.8.2        The contents octets shall not contain any octets.
        NOTE – The length octet is zero.

  EXAMPLE
  If of type NULL, the NULL value can be encoded as:
               Null Length
               0516 0016
-/

/- RFC text (verbatim):
X.690 8.7.1:
  8.7.1        The encoding of an octetstring value shall be either primitive or constructed at the option of the sender.
        NOTE – Where it is necessary to transfer part of an octet string before the entire octetstring is available, the constructed encoding is
        used.

X.690 8.7.2:
  8.7.2     The primitive encoding contains zero, one or more contents octets equal in value to the octets in the data value, in
  the order they appear in the data value, and with the most significant bit of an octet of the data value aligned with the most
  significant bit of an octet of the contents octets.

X.690 8.7.3:
  8.7.3        The contents octets for the constructed encoding shall consist of zero, one, or more encodings.
        NOTE – Each such encoding includes identifier, length, and contents octets, and may include end-of-contents octets if it is constructed.

X.690 10.2:
  10.2        String encoding forms
  For bitstring, octetstring and restricted character string types, the constructed form of encoding shall not be used. (Contrast
  with 8.23.6.)
-/

/- RFC text (verbatim):
X.690 8.7.3:
  8.7.3        The contents octets for the constructed encoding shall consist of zero, one, or more encodings.
        NOTE – Each such encoding includes identifier, length, and contents octets, and may include end-of-contents octets if it is constructed.
-/

/- RFC text (verbatim):
X.690 8.6.2:
  8.6.2        The contents octets for the primitive encoding shall contain an initial octet followed by zero, one or more subsequent
  octets.

X.690 8.6.2.2:
  8.6.2.2 The initial octet shall encode, as an unsigned binary integer with bit 1 as the least significant bit, the number of
  unused bits in the final subsequent octet. The number shall be in the range zero to seven.

X.690 8.6.2.3:
  8.6.2.3      If the bitstring is empty, there shall be no subsequent octets, and the initial octet shall be zero.

X.690 11.2.1:
  11.2.1      Each unused bit in the final octet of the encoding of a bit string value shall be set to zero.
-/

/- RFC text (verbatim):
X.690 8.6.1:
  8.6.1        The encoding of a bitstring value shall be either primitive or constructed at the option of the sender.
        NOTE – Where it is necessary to transfer part of a bit string before the entire bitstring is available, the constructed encoding is used.

X.690 8.6.4:
  8.6.4     To encode a bitstring value in this way, it is segmented. Each segment shall consist of a series of consecutive bits
  of the value, and with the possible exception of the last, shall contain a number of bits which is a multiple of eight. Each bit
  in the overall value shall be in precisely one segment, but there shall be no significance placed on the segment boundaries.
        NOTE – A segment may be of size zero, i.e. contain no bits.

X.690 10.2:
  10.2        String encoding forms
  For bitstring, octetstring and restricted character string types, the constructed form of encoding shall not be used. (Contrast
  with 8.23.6.)
-/

/- RFC text (verbatim):
X.690 8.6.4:
  8.6.4     To encode a bitstring value in this way, it is segmented. Each segment shall consist of a series of consecutive bits
  of the value, and with the possible exception of the last, shall contain a number of bits which is a multiple of eight. Each bit
  in the overall value shall be in precisely one segment, but there shall be no significance placed on the segment boundaries.
        NOTE – A segment may be of size zero, i.e. contain no bits.
-/

/- RFC text (verbatim):
X.690 11.6:
  11.6      Set-of components
  The encodings of the component values of a set-of value shall appear in ascending order, the encodings being compared as
  octet strings with the shorter components being padded at their trailing end with 0-octets.
     NOTE – The padding octets are for comparison purposes only and do not appear in the encodings.

X.690 8.12.3:
  8.12.3       The order of data values need not be preserved by the encoding and subsequent decoding.
-/

/- RFC text (verbatim):
X.690 8.20:
  8.20       Encoding of a relative object identifier value
     NOTE – The encoding of the object identifier components in a relative object identifier is the same as the encoding of components
     (after the second) in an object identifier.
-/

/- RFC text (verbatim):
X.680 41.2:
  41.2      Table 9 lists the characters which can appear in the NumericString type and NumericString character
  abstract syntax.

                                                      Table 9 – NumericString
                                                     Name                  Graphic
                                                     Digits                0, 1, ... 9
                                                     Space                  (space)
-/

/- RFC text (verbatim):
X.690 8.5.8:
  8.5.8      When decimal encoding is used (bits 8 to 7 = 00), all the contents octets following the first contents octet form a
  field, as the term is used in ISO 6093, of a length chosen by the sender, and encoded according to ISO 6093. The choice of
  ISO 6093 number representation is specified by bits 6 to 1 of the first contents octet as follows:
             Bits 6 to 1      Number representation
             00 0001          ISO 6093 NR1 form
             00 0010          ISO 6093 NR2 form
             00 0011          ISO 6093 NR3 form
  The remaining values of bits 6 to 1 are reserved for further editions of this Recommendation | International Standard.

  There shall be no use of scaling factors specified in accompanying documentation (see ISO 6093).
        NOTE 1 – The recommendations in ISO 6093 concerning the use of at least one digit to the left of the decimal mark are also
        recommended in this Recommendation | International Standard, but are not mandatory.
        NOTE 2 – Use of the normalized form (see ISO 6093) is a sender's option, and has no significance.
-/

/- RFC text (verbatim):
X.690 11.3.2:
  11.3.2 If the encoding represents a real value whose base B is 10, then decimal encoding shall be used. In forming the
  encoding, the following applies:
-/

/- RFC text (verbatim):
X.690 8.5.6:
  8.5.6        Bit 8 of the first contents octet shall be set as follows:
               a)    if bit 8 = 1, then the binary encoding specified in 8.5.7 applies;

             b)   if bit 8 = 0 and bit 7 = 0, then the decimal encoding specified in 8.5.8 applies;
             c)   if bit 8 = 0 and bit 7 = 1, then either a "SpecialRealValue" (see Rec. ITU-T X.680 | ISO/IEC 8824-1) or the
                  value minus zero is encoded as specified in 8.5.9.

X.690 8.5.7:
  8.5.7      When binary encoding is used (bit 8 = 1), then if the mantissa M is non-zero, it shall be represented by a sign S, a
  positive integer value N and a binary scaling factor F, such that:
                                                          M = S  N  2F
                                                          0F<4
                                                          S = +1 or –1
      NOTE – The binary scaling factor F is required under certain circumstances in order to align the implied point of the mantissa to the
      position required by the encoding rules of this subclause. This alignment cannot always be achieved by modification of the exponent
      E. If the base B' used for encoding is 8 or 16, the implied point can only be moved in steps of 3 or 4 bits, respectively, by changing the
      component E. Therefore, values of the binary scaling factor F other than zero may be required in order to move the implied point to the
      required position.
-/

/- RFC text (verbatim):
X.690 8.5:
  8.5          Encoding of a real value
  8.5.1        The encoding of a real value shall be primitive.
  8.5.2        If the real value is the value plus zero, there shall be no contents octets in the encoding.
  8.5.3        If the real value is the value minus zero, then it shall be encoded as specified in 8.5.9.
  8.5.4      For a non-zero real value, if the base of the abstract value is 10, then the base of the encoded value shall be 10, and
  if the base of the abstract value is 2 the base of the encoded value shall be 2, 8 or 16 as a sender's option.
  8.5.5     If the real value is non-zero, then the base used for the encoding shall be B' as specified in 8.5.4. If B' is 2, 8 or 16,
  a binary encoding, specified in 8.5.7, shall be used. If B' is 10, a character encoding, specified in 8.5.8, shall be used.
  8.5.6        Bit 8 of the first contents octet shall be set as follows:
               a)    if bit 8 = 1, then the binary encoding specified in 8.5.7 applies;

             b)   if bit 8 = 0 and bit 7 = 0, then the decimal encoding specified in 8.5.8 applies;
             c)   if bit 8 = 0 and bit 7 = 1, then either a "SpecialRealValue" (see Rec. ITU-T X.680 | ISO/IEC 8824-1) or the
                  value minus zero is encoded as specified in 8.5.9.
  8.5.7      When binary encoding is used (bit 8 = 1), then if the mantissa M is non-zero, it shall be represented by a sign S, a
  positive integer value N and a binary scaling factor F, such that:
                                                          M = S  N  2F
                                                          0F<4
                                                          S = +1 or –1
      NOTE – The binary scaling factor F is required under certain circumstances in order to align the implied point of the mantissa to the
      position required by the encoding rules of this subclause. This alignment cannot always be achieved by modification of the exponent
      E. If the base B' used for encoding is 8 or 16, the implied point can only be moved in steps of 3 or 4 bits, respectively, by changing the
      component E. Therefore, values of the binary scaling factor F other than zero may be required in order to move the implied point to the
      required position.

  8.5.7.1    Bit 7 of the first contents octets shall be 1 if S is –1 and 0 otherwise.
  8.5.7.2    Bits 6 to 5 of the first contents octets shall encode the value of the base B' as follows:
             Bits 6 to 5      Base
             00               base 2
             01               base 8
             10               base 16
             11               Reserved for further editions of this Recommendation | International Standard.
  8.5.7.3 Bits 4 to 3 of the first contents octet shall encode the value of the binary scaling factor F as an unsigned binary
  integer.
  8.5.7.4    Bits 2 to 1 of the first contents octet shall encode the format of the exponent as follows:
             a)   if bits 2 to 1 are 00, then the second contents octet encodes the value of the exponent as a two's complement
                  binary number;
             b)   if bits 2 to 1 are 01, then the second and third contents octets encode the value of the exponent as a two's
                  complement binary number;
             c)   if bits 2 to 1 are 10, then the second, third and fourth contents octets encode the value of the exponent as a
                  two's complement binary number;
             d)   if bits 2 to 1 are 11, then the second contents octet encodes the number of octets, X say, (as an unsigned binary
                  number) used to encode the value of the exponent, and the third up to the (X plus 3) th (inclusive) contents
                  octets encode the value of the exponent as a two's complement binary number; the value of X shall be at least
                  one; the first nine bits of the transmitted exponent shall not be all zeros or all ones.
  8.5.7.5    The remaining contents octets encode the value of the integer N (see 8.5.7) as an unsigned binary number.
      NOTE 1 – For non-canonical BER there is no requirement for floating point normalization of the mantissa. This allows an implementer
      to transmit octets containing the mantissa without performing shift functions on the mantissa in memory. In the Canonical Encoding
      Rules and the Distinguished Encoding Rules normalization is specified and the mantissa (unless it is 0) needs to be repeatedly shifted
      until the least significant bit is a 1.
      NOTE 2 – This representation of real numbers is very different from the formats normally used in floating point hardware, but has been
      designed to be easily converted to and from such formats (see Annex C).

  8.5.8      When decimal encoding is used (bits 8 to 7 = 00), all the contents octets following the first contents octet form a
  field, as the term is used in ISO 6093, of a length chosen by the sender, and encoded according to ISO 6093. The choice of
  ISO 6093 number representation is specified by bits 6 to 1 of the first contents octet as follows:
             Bits 6 to 1      Number representation
             00 0001          ISO 6093 NR1 form
             00 0010          ISO 6093 NR2 form
             00 0011          ISO 6093 NR3 form
  The remaining values of bits 6 to 1 are reserved for further editions of this Recommendation | International Standard.

  There shall be no use of scaling factors specified in accompanying documentation (see ISO 6093).
        NOTE 1 – The recommendations in ISO 6093 concerning the use of at least one digit to the left of the decimal mark are also
        recommended in this Recommendation | International Standard, but are not mandatory.
        NOTE 2 – Use of the normalized form (see ISO 6093) is a sender's option, and has no significance.

  8.5.9    When "SpecialRealValues" or minus zero are to be encoded (bits 8 to 7 = 01), there shall be only one contents octet,
  with values as follows:
               01000000         Value is PLUS-INFINITY
               01000001         Value is MINUS-INFINITY
               01000010         Value is NOT-A-NUMBER
               01000011         Value is minus zero
  All other values having bits 8 and 7 equal to 0 and 1 respectively are reserved for addenda to this Recommendation |
  International Standard.

X.690 11.3:
  11.3        Real values
  11.3.1 If the encoding represents a real value whose base B is 2, then binary encoding employing base 2 shall be used.
  Before encoding, the mantissa M and exponent E are chosen so that M is either 0 or is odd.
       NOTE – This is necessary because the same real value can be regarded as both {M, 2, E} and {M', 2, E'} with M  M' if, for some non-
       zero integer n:
                                                          M' = M  2–n
                                                          E' = E + n
  In encoding the value, the binary scaling factor F shall be zero, and M and E shall each be represented in the fewest octets
  necessary.
  11.3.2 If the encoding represents a real value whose base B is 10, then decimal encoding shall be used. In forming the
  encoding, the following applies:
  11.3.2.1 The ISO 6093 NR3 form shall be used (see 8.5.8).
  11.3.2.2 SPACE shall not be used within the encoding.
  11.3.2.3 If the real value is negative, then it shall begin with a MINUS SIGN (–), otherwise, it shall begin with a digit.
  11.3.2.4 Neither the first nor the last digit of the mantissa may be a 0.
  11.3.2.5 The last digit in the mantissa shall be immediately followed by FULL STOP (.), followed by the exponent-mark "E".
  11.3.2.6 If the exponent has the value 0, it shall be written "+0", otherwise the exponent's first digit shall not be zero, and
  PLUS SIGN shall not be used.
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
-/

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
