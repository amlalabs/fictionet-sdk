module

/-! Verbatim RFC quotes for `StructuredFields` (part 3). -/

/- RFC text (verbatim):
RFC 9651 4.1.5:
  4.1.5.  Serializing a Decimal

     Given a decimal number as input_decimal, return an ASCII string
     suitable for use in an HTTP field value.

     1.   If input_decimal is not a decimal number, fail serialization.

     2.   If input_decimal has more than three significant digits to the
          right of the decimal point, round it to three decimal places,
          rounding the final digit to the nearest value, or to the even
          value if it is equidistant.

     3.   If input_decimal has more than 12 significant digits to the left
          of the decimal point after rounding, fail serialization.

     4.   Let output be an empty string.

     5.   If input_decimal is less than (but not equal to) 0, append "-"
          to output.

     6.   Append input_decimal's integer component represented in base 10
          (using only decimal digits) to output; if it is zero, append
          "0".

     7.   Append "." to output.

     8.   If input_decimal's fractional component is zero, append "0" to
          output.

     9.   Otherwise, append the significant digits of input_decimal's
          fractional component represented in base 10 (using only decimal
          digits) to output.

     10.  Return output.

RFC 9651 3.3.2:
     Note that the serialization algorithm (Section 4.1.5) rounds input
     with more than three digits of precision in the fractional component.
     If an alternative rounding strategy is desired, this should be
     specified by the field definition to occur before serialization.
-/

/- RFC text (verbatim):
RFC 9651 4.1.6:
  4.1.6.  Serializing a String

     Given a String as input_string, return an ASCII string suitable for
     use in an HTTP field value.

     1.  Convert input_string into a sequence of ASCII characters; if
         conversion fails, fail serialization.

     2.  If input_string contains characters in the range %x00-1f or %x7f-
         ff (i.e., not in VCHAR or SP), fail serialization.

     3.  Let output be the string DQUOTE.

     4.  For each character char in input_string:

         1.  If char is "\" or DQUOTE:

             1.  Append "\" to output.

         2.  Append char to output.

     5.  Append DQUOTE to output.

     6.  Return output.
-/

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

/- RFC text (verbatim):
RFC 9651 4.1.8:
  4.1.8.  Serializing a Byte Sequence

     Given a Byte Sequence as input_bytes, return an ASCII string suitable
     for use in an HTTP field value.

     1.  If input_bytes is not a sequence of bytes, fail serialization.

     2.  Let output be an empty string.

     3.  Append ":" to output.

     4.  Append the result of base64-encoding input_bytes as per
         [RFC4648], Section 4, taking account of the requirements below.

     5.  Append ":" to output.

     6.  Return output.

     The encoded data is required to be padded with "=", as per [RFC4648],
     Section 3.2.

     Likewise, encoded data SHOULD have pad bits set to zero, as per
     [RFC4648], Section 3.5, unless it is not possible to do so due to
     implementation constraints.

RFC 4648 4:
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
-/

/- RFC text (verbatim):
RFC 9651 4.1.11:
  4.1.11.  Serializing a Display String

     Given a sequence of Unicode code points as input_sequence, return an
     ASCII string suitable for use in an HTTP field value.

     1.  If input_sequence is not a sequence of Unicode code points, fail
         serialization.

     2.  Let byte_array be the result of applying UTF-8 encoding
         (Section 3 of [UTF8]) to input_sequence.  If encoding fails, fail
         serialization.

     3.  Let encoded_string be a string containing "%" followed by DQUOTE.

     4.  For each byte in byte_array:

         1.  If byte is %x25 ("%"), %x22 (DQUOTE), or in the ranges
             %x00-1f or %x7f-ff:

             1.  Append "%" to encoded_string.

             2.  Let encoded_byte be the result of applying base16
                 encoding (Section 8 of [RFC4648]) to byte, with any
                 alphabetic characters converted to lowercase.

             3.  Append encoded_byte to encoded_string.

         2.  Otherwise, decode byte as an ASCII character and append the
             result to encoded_string.

     5.  Append DQUOTE to encoded_string.

     6.  Return encoded_string.

     Note that [UTF8] prohibits the encoding of code points between U+D800
     and U+DFFF (surrogates); if they occur in input_sequence,
     serialization will fail.
-/

/- RFC text (verbatim):
RFC 9651 4.1.11:
  4.1.11.  Serializing a Display String

     Given a sequence of Unicode code points as input_sequence, return an
     ASCII string suitable for use in an HTTP field value.

     1.  If input_sequence is not a sequence of Unicode code points, fail
         serialization.

     2.  Let byte_array be the result of applying UTF-8 encoding
         (Section 3 of [UTF8]) to input_sequence.  If encoding fails, fail
         serialization.

     3.  Let encoded_string be a string containing "%" followed by DQUOTE.

     4.  For each byte in byte_array:

         1.  If byte is %x25 ("%"), %x22 (DQUOTE), or in the ranges
             %x00-1f or %x7f-ff:

             1.  Append "%" to encoded_string.

             2.  Let encoded_byte be the result of applying base16
                 encoding (Section 8 of [RFC4648]) to byte, with any
                 alphabetic characters converted to lowercase.

             3.  Append encoded_byte to encoded_string.

         2.  Otherwise, decode byte as an ASCII character and append the
             result to encoded_string.

     5.  Append DQUOTE to encoded_string.

     6.  Return encoded_string.

     Note that [UTF8] prohibits the encoding of code points between U+D800
     and U+DFFF (surrogates); if they occur in input_sequence,
     serialization will fail.
-/

/- RFC text (verbatim):
RFC 9651 4.1.3.1:
  4.1.3.1.  Serializing a Bare Item

     Given an Item as input_item, return an ASCII string suitable for use
     in an HTTP field value.

     1.  If input_item is an Integer, return the result of running
         Serializing an Integer (Section 4.1.4) with input_item.

     2.  If input_item is a Decimal, return the result of running
         Serializing a Decimal (Section 4.1.5) with input_item.

     3.  If input_item is a String, return the result of running
         Serializing a String (Section 4.1.6) with input_item.

     4.  If input_item is a Token, return the result of running
         Serializing a Token (Section 4.1.7) with input_item.

     5.  If input_item is a Byte Sequence, return the result of running
         Serializing a Byte Sequence (Section 4.1.8) with input_item.

     6.  If input_item is a Boolean, return the result of running
         Serializing a Boolean (Section 4.1.9) with input_item.

     7.  If input_item is a Date, return the result of running Serializing
         a Date (Section 4.1.10) with input_item.

     8.  If input_item is a Display String, return the result of running
         Serializing a Display String (Section 4.1.11) with input_item.

     9.  Otherwise, fail serialization.

RFC 9651 4.1.7:
  4.1.7.  Serializing a Token

     Given a Token as input_token, return an ASCII string suitable for use
     in an HTTP field value.

     1.  Convert input_token into a sequence of ASCII characters; if
         conversion fails, fail serialization.

     2.  If the first character of input_token is not ALPHA or "*", or the
         remaining portion contains a character not in tchar, ":", or "/",
         fail serialization.

     3.  Let output be an empty string.

     4.  Append input_token to output.

     5.  Return output.

RFC 9651 4.1.9:
  4.1.9.  Serializing a Boolean

     Given a Boolean as input_boolean, return an ASCII string suitable for
     use in an HTTP field value.

     1.  If input_boolean is not a boolean, fail serialization.

     2.  Let output be an empty string.

     3.  Append "?" to output.

     4.  If input_boolean is true, append "1" to output.

     5.  If input_boolean is false, append "0" to output.

     6.  Return output.

RFC 9651 4.1.10:
  4.1.10.  Serializing a Date

     Given a Date as input_date, return an ASCII string suitable for use
     in an HTTP field value.

     1.  Let output be "@".

     2.  Append to output the result of running Serializing an Integer
         with input_date (Section 4.1.4).

     3.  Return output.
-/

/- RFC text (verbatim):
RFC 9651 4.1.1.3:
  4.1.1.3.  Serializing a Key

     Given a key as input_key, return an ASCII string suitable for use in
     an HTTP field value.

     1.  Convert input_key into a sequence of ASCII characters; if
         conversion fails, fail serialization.

     2.  If input_key contains characters not in lcalpha, DIGIT, "_", "-",
         ".", or "*", fail serialization.

     3.  If the first character of input_key is not lcalpha or "*", fail
         serialization.

     4.  Let output be an empty string.

     5.  Append input_key to output.

     6.  Return output.
-/

/- RFC text (verbatim):
RFC 9651 3.1.2:
     Parameters are an ordered map of key-value pairs that are associated
     with an Item (Section 3.3) or Inner List (Section 3.1.1).  The keys
     are unique within the scope of the Parameters they occur within, and
     the values are bare items (i.e., they themselves cannot be
     parameterized; see Section 3.3).

RFC 9651 3.2:
     Dictionaries are ordered maps of key-value pairs, where the keys are
     short textual strings and the values are Items (Section 3.3) or
     arrays of Items, both of which can be Parameterized (Section 3.1.2).
     There can be zero or more members, and their keys are unique in the
     scope of the Dictionary they occur within.
-/

/- RFC text (verbatim):
RFC 9651 4.1.1.2:
  4.1.1.2.  Serializing Parameters

     Given an ordered Dictionary as input_parameters (each member having a
     param_key and a param_value), return an ASCII string suitable for use
     in an HTTP field value.

     1.  Let output be an empty string.

     2.  For each param_key with a value of param_value in
         input_parameters:

         1.  Append ";" to output.

         2.  Append the result of running Serializing a Key
             (Section 4.1.1.3) with param_key to output.

         3.  If param_value is not Boolean true:

             1.  Append "=" to output.

             2.  Append the result of running Serializing a bare Item
                 (Section 4.1.3.1) with param_value to output.

     3.  Return output.

RFC 9651 3.1.2:
     Parameters whose value is Boolean (see Section 3.3.6) true MUST omit
     that value when serialized.  For example, the "a" parameter here is
     true, while the "b" parameter is false:
-/

/- RFC text (verbatim):
RFC 9651 4.1.1.2:
  4.1.1.2.  Serializing Parameters

     Given an ordered Dictionary as input_parameters (each member having a
     param_key and a param_value), return an ASCII string suitable for use
     in an HTTP field value.

     1.  Let output be an empty string.

     2.  For each param_key with a value of param_value in
         input_parameters:

         1.  Append ";" to output.

         2.  Append the result of running Serializing a Key
             (Section 4.1.1.3) with param_key to output.

         3.  If param_value is not Boolean true:

             1.  Append "=" to output.

             2.  Append the result of running Serializing a bare Item
                 (Section 4.1.3.1) with param_value to output.

     3.  Return output.
-/

/- RFC text (verbatim):
RFC 9651 4.1.3:
  4.1.3.  Serializing an Item

     Given an Item as bare_item and Parameters as item_parameters, return
     an ASCII string suitable for use in an HTTP field value.

     1.  Let output be an empty string.

     2.  Append the result of running Serializing a Bare Item
         (Section 4.1.3.1) with bare_item to output.

     3.  Append the result of running Serializing Parameters
         (Section 4.1.1.2) with item_parameters to output.

     4.  Return output.
-/

/- RFC text (verbatim):
RFC 9651 4.1.1.1:
  4.1.1.1.  Serializing an Inner List

     Given an array of (member_value, parameters) tuples as inner_list,
     and parameters as list_parameters, return an ASCII string suitable
     for use in an HTTP field value.

     1.  Let output be the string "(".

     2.  For each (member_value, parameters) of inner_list:

         1.  Append the result of running Serializing an Item
             (Section 4.1.3) with (member_value, parameters) to output.

         2.  If more values remain in inner_list, append a single SP to
             output.

     3.  Append ")" to output.

     4.  Append the result of running Serializing Parameters
         (Section 4.1.1.2) with list_parameters to output.

     5.  Return output.

RFC 9651 4.1.1:
  4.1.1.  Serializing a List

     Given an array of (member_value, parameters) tuples as input_list,
     return an ASCII string suitable for use in an HTTP field value.

     1.  Let output be an empty string.

     2.  For each (member_value, parameters) of input_list:

         1.  If member_value is an array, append the result of running
             Serializing an Inner List (Section 4.1.1.1) with
             (member_value, parameters) to output.

         2.  Otherwise, append the result of running Serializing an Item
             (Section 4.1.3) with (member_value, parameters) to output.

         3.  If more member_values remain in input_list:

             1.  Append "," to output.

             2.  Append a single SP to output.

     3.  Return output.
-/

/- RFC text (verbatim):
RFC 9651 4.1.2:
  4.1.2.  Serializing a Dictionary

     Given an ordered Dictionary as input_dictionary (each member having a
     member_key and a tuple value of (member_value, parameters)), return
     an ASCII string suitable for use in an HTTP field value.

     1.  Let output be an empty string.

     2.  For each member_key with a value of (member_value, parameters) in
         input_dictionary:

         1.  Append the result of running Serializing a Key
             (Section 4.1.1.3) with member's member_key to output.

         2.  If member_value is Boolean true:

             1.  Append the result of running Serializing Parameters
                 (Section 4.1.1.2) with parameters to output.

         3.  Otherwise:

             1.  Append "=" to output.

             2.  If member_value is an array, append the result of running
                 Serializing an Inner List (Section 4.1.1.1) with
                 (member_value, parameters) to output.

             3.  Otherwise, append the result of running Serializing an
                 Item (Section 4.1.3) with (member_value, parameters) to
                 output.

         4.  If more members remain in input_dictionary:

             1.  Append "," to output.

             2.  Append a single SP to output.

     3.  Return output.
-/

/- RFC text (verbatim):
RFC 9651 4.1:
  4.1.  Serializing Structured Fields

     Given a structure defined in this specification, return an ASCII
     string suitable for use in an HTTP field value.

     1.  If the structure is a Dictionary or List and its value is empty
         (i.e., it has no members), do not serialize the field at all
         (i.e., omit both the field-name and field-value).

     2.  If the structure is a List, let output_string be the result of
         running Serializing a List (Section 4.1.1) with the structure.

     3.  Else, if the structure is a Dictionary, let output_string be the
         result of running Serializing a Dictionary (Section 4.1.2) with
         the structure.

     4.  Else, if the structure is an Item, let output_string be the
         result of running Serializing an Item (Section 4.1.3) with the
         structure.

     5.  Else, fail serialization.

     6.  Return output_string converted into an array of bytes, using
         ASCII encoding [RFC0020].
-/

/- RFC text (verbatim):
RFC 9651 4.1:
     6.  Return output_string converted into an array of bytes, using
         ASCII encoding [RFC0020].
-/

/- RFC text (verbatim):
RFC 9651 4.1:
  4.1.  Serializing Structured Fields

     Given a structure defined in this specification, return an ASCII
     string suitable for use in an HTTP field value.

     1.  If the structure is a Dictionary or List and its value is empty
         (i.e., it has no members), do not serialize the field at all
         (i.e., omit both the field-name and field-value).

     2.  If the structure is a List, let output_string be the result of
         running Serializing a List (Section 4.1.1) with the structure.

     3.  Else, if the structure is a Dictionary, let output_string be the
         result of running Serializing a Dictionary (Section 4.1.2) with
         the structure.

     4.  Else, if the structure is an Item, let output_string be the
         result of running Serializing an Item (Section 4.1.3) with the
         structure.

     5.  Else, fail serialization.

     6.  Return output_string converted into an array of bytes, using
         ASCII encoding [RFC0020].
-/

/- RFC text (verbatim):
RFC 9651 4.2:
     Given an array of bytes as input_bytes that represent the chosen
     field's field-value (which is empty if that field is not present) and
     field_type (one of "dictionary", "list", or "item"), return the
     parsed field value.

RFC 9651 4.1:
  4.1.  Serializing Structured Fields

     Given a structure defined in this specification, return an ASCII
     string suitable for use in an HTTP field value.
-/
