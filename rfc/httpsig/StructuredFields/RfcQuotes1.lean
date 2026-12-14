module

/-! Verbatim RFC quotes for `StructuredFields` (part 1). -/

/- RFC text (verbatim):
RFC 9651 3.3:
  3.3.  Items

     An Item can be an Integer (Section 3.3.1), a Decimal (Section 3.3.2),
     a String (Section 3.3.3), a Token (Section 3.3.4), a Byte Sequence
     (Section 3.3.5), a Boolean (Section 3.3.6), or a Date
     (Section 3.3.7).  It can have associated parameters (Section 3.1.2).

RFC 9651 3.3.1:
     Integers have a range of -999,999,999,999,999 to 999,999,999,999,999
     inclusive (i.e., up to fifteen digits, signed), for IEEE 754
     compatibility [IEEE754].

RFC 9651 3.3.2:
     Decimals are numbers with an integer and a fractional component.  The
     integer component has at most 12 digits; the fractional component has
     at most three digits.

RFC 9651 3.3.3:
     Strings are zero or more printable ASCII [RFC0020] characters (i.e.,
     the range %x20 to %x7E).  Note that this excludes tabs, newlines,
     carriage returns, etc.

RFC 9651 3.3.4:
     Tokens are short textual words that begin with an alphabetic
     character or "*", followed by zero to many token characters, which
     are the same as those allowed by the "token" ABNF rule defined in
     [HTTP] plus the ":" and "/" characters.

RFC 9651 3.3.5:
     Byte Sequences can be conveyed in Structured Fields.

     When serialized in a textual HTTP field, a Byte Sequence is delimited
     with colons and encoded using base64 ([RFC4648], Section 4).  For

RFC 9651 3.3.6:
     Boolean values can be conveyed in Structured Fields.

     When serialized in a textual HTTP field, a Boolean is indicated with
     a leading "?" character followed by a "1" for a true value or "0" for
     false.  For example:

RFC 9651 3.3.7:
     Dates have a data model that is similar to Integers, representing a
     (possibly negative) delta in seconds from 1970-01-01T00:00:00Z,
     excluding leap seconds.  Accordingly, their serialization in textual
     HTTP fields is similar to that of Integers, distinguished from them
     with a leading "@".

RFC 9651 3.3.8:
     Display Strings are similar to Strings, in that they consist of zero
     or more characters, but they allow Unicode scalar values (i.e., all
     Unicode code points except for surrogates), unlike Strings.
-/

/- RFC text (verbatim):
RFC 9651 3.1.2:
     Note that parameters are ordered, and parameter keys cannot contain
     uppercase letters.

RFC 9651 3.2:
     When serialized as a textual HTTP field, members are ordered as
     serialized and separated by a comma with optional whitespace.  Member
     keys cannot contain uppercase characters.  Keys and values are
     separated by "=" (without whitespace).  For example:
-/

/- RFC text (verbatim):
RFC 9651 3.1.2:
     Parameters are an ordered map of key-value pairs that are associated
     with an Item (Section 3.3) or Inner List (Section 3.1.1).  The keys
     are unique within the scope of the Parameters they occur within, and
     the values are bare items (i.e., they themselves cannot be
     parameterized; see Section 3.3).

     Implementations MUST provide access to Parameters both by index and
     by key.  Specifications MAY use either means of accessing them.

RFC 9651 3.2:
     Dictionaries are ordered maps of key-value pairs, where the keys are
     short textual strings and the values are Items (Section 3.3) or
     arrays of Items, both of which can be Parameterized (Section 3.1.2).
     There can be zero or more members, and their keys are unique in the
     scope of the Dictionary they occur within.

     Implementations MUST provide access to Dictionaries both by index and
     by key.  Specifications MAY use either means of accessing the
     members.
-/

/- RFC text (verbatim):
RFC 9651 3.1.2:
     Parameters are an ordered map of key-value pairs that are associated
     with an Item (Section 3.3) or Inner List (Section 3.1.1).  The keys
     are unique within the scope of the Parameters they occur within, and
     the values are bare items (i.e., they themselves cannot be
     parameterized; see Section 3.3).

     Implementations MUST provide access to Parameters both by index and
     by key.  Specifications MAY use either means of accessing them.

     Note that parameters are ordered, and parameter keys cannot contain
     uppercase letters.
-/

/- RFC text (verbatim):
RFC 9651 3.3:
  3.3.  Items

     An Item can be an Integer (Section 3.3.1), a Decimal (Section 3.3.2),
     a String (Section 3.3.3), a Token (Section 3.3.4), a Byte Sequence
     (Section 3.3.5), a Boolean (Section 3.3.6), or a Date
     (Section 3.3.7).  It can have associated parameters (Section 3.1.2).
-/

/- RFC text (verbatim):
RFC 9651 3.1:
     Lists are arrays of zero or more members, each of which can be an
     Item (Section 3.3) or an Inner List (Section 3.1.1), both of which
     can be Parameterized (Section 3.1.2).

RFC 9651 3.1.1:
     An Inner List is an array of zero or more Items (Section 3.3).  Both
     the individual Items and the Inner List itself can be Parameterized
     (Section 3.1.2).
-/

/- RFC text (verbatim):
RFC 9651 3:
     In summary:

     *  There are three top-level types that an HTTP field can be defined
        as: Lists, Dictionaries, and Items.

RFC 9651 4.2:
     Given an array of bytes as input_bytes that represent the chosen
     field's field-value (which is empty if that field is not present) and
     field_type (one of "dictionary", "list", or "item"), return the
     parsed field value.
-/

/- RFC text (verbatim):
RFC 9651 3:
     In summary:

     *  There are three top-level types that an HTTP field can be defined
        as: Lists, Dictionaries, and Items.

     *  Lists and Dictionaries are containers; their members can be Items
        or Inner Lists (which are themselves arrays of Items).

     *  Both Items and Inner Lists can be Parameterized with key/value
        pairs.
-/

/- RFC text (verbatim):
RFC 9651 3.1.2:
     Implementations MUST provide access to Parameters both by index and
     by key.  Specifications MAY use either means of accessing them.

RFC 9651 3.2:
     Implementations MUST provide access to Dictionaries both by index and
     by key.  Specifications MAY use either means of accessing the
     members.
-/

/- RFC text (verbatim):
RFC 9651 3.1.2:
     Implementations MUST provide access to Parameters both by index and
     by key.  Specifications MAY use either means of accessing them.

RFC 9651 3.2:
     Implementations MUST provide access to Dictionaries both by index and
     by key.  Specifications MAY use either means of accessing the
     members.
-/

/- RFC text (verbatim):
RFC 9651 3.2:
     Typically, a field specification will define the semantics of
     Dictionaries by specifying the allowed type(s) for individual members
     by their keys, as well as whether their presence is required or
     optional.  Recipients MUST ignore members whose keys are undefined or
     unknown, unless the field's specification specifically disallows
     them.
-/

/- RFC text (verbatim):
RFC 9651 4.2.2:
         4.   If dictionary already contains a key this_key (comparing
              character for character), overwrite its value with member.

         5.   Otherwise, append key this_key with value member to
              dictionary.

RFC 9651 4.2.3.2:
         7.  If parameters already contains a key param_key (comparing
             character for character), overwrite its value with
             param_value.

         8.  Otherwise, append key param_key with value param_value to
             parameters.
-/

/- RFC text (verbatim):
RFC 5234 B.1:
           DIGIT          =  %x30-39
-/

/- RFC text (verbatim):
RFC 9651 Appendix C:
     lcalpha       = %x61-7A ; a-z
-/

/- RFC text (verbatim):
RFC 5234 B.1:
           ALPHA          =  %x41-5A / %x61-7A   ; A-Z / a-z
-/

/- RFC text (verbatim):
RFC 9651 4.2.3.3:
     1.  If the first character of input_string is not lcalpha or "*",
         fail parsing.
-/

/- RFC text (verbatim):
RFC 9651 4.2.3.3:
         1.  If the first character of input_string is not one of lcalpha,
             DIGIT, "_", "-", ".", or "*", return output_string.
-/

/- RFC text (verbatim):
RFC 9651 4.2.6:
     1.  If the first character of input_string is not ALPHA or "*", fail
         parsing.
-/

/- RFC text (verbatim):
RFC 9651 4.2.6:
         1.  If the first character of input_string is not in tchar, ":",
             or "/", return output_string.

RFC 9110 5.6.2:
       token          = 1*tchar

       tchar          = "!" / "#" / "$" / "%" / "&" / "'" / "*"
                      / "+" / "-" / "." / "^" / "_" / "`" / "|" / "~"
                      / DIGIT / ALPHA
                      ; any VCHAR, except delimiters
-/

/- RFC text (verbatim):
RFC 9651 4.2.5:
         4.  Else, if char is in the range %x00-1f or %x7f-ff (i.e., it is
             not in VCHAR or SP), fail parsing.

RFC 9651 3.3.3:
     Strings are zero or more printable ASCII [RFC0020] characters (i.e.,
     the range %x20 to %x7E).  Note that this excludes tabs, newlines,
     carriage returns, etc.
-/

/- RFC text (verbatim):
RFC 9651 4.2:
     2.  Discard any leading SP characters from input_string.
-/

/- RFC text (verbatim):
RFC 9110 5.6.3:
       OWS            = *( SP / HTAB )
                      ; optional whitespace
-/

/- RFC text (verbatim):
RFC 9651 4.2.3.3:
  4.2.3.3.  Parsing a Key

     Given an ASCII string as input_string, return a key. input_string is
     modified to remove the parsed value.

     1.  If the first character of input_string is not lcalpha or "*",
         fail parsing.

     2.  Let output_string be an empty string.

     3.  While input_string is not empty:

         1.  If the first character of input_string is not one of lcalpha,
             DIGIT, "_", "-", ".", or "*", return output_string.

         2.  Let char be the result of consuming the first character of
             input_string.

         3.  Append char to output_string.

     4.  Return output_string.
-/

/- RFC text (verbatim):
RFC 9651 4.2.6:
  4.2.6.  Parsing a Token

     Given an ASCII string as input_string, return a Token. input_string
     is modified to remove the parsed value.

     1.  If the first character of input_string is not ALPHA or "*", fail
         parsing.

     2.  Let output_string be an empty string.

     3.  While input_string is not empty:

         1.  If the first character of input_string is not in tchar, ":",
             or "/", return output_string.

         2.  Let char be the result of consuming the first character of
             input_string.

         3.  Append char to output_string.

     4.  Return output_string.
-/

/- RFC text (verbatim):
RFC 9651 4.2.4:
     10.  Let output_number be the product of output_number and sign.
-/

/- RFC text (verbatim):
RFC 9651 3.3.1:
     Integers have a range of -999,999,999,999,999 to 999,999,999,999,999
     inclusive (i.e., up to fifteen digits, signed), for IEEE 754
     compatibility [IEEE754].
-/

/- RFC text (verbatim):
RFC 9651 3.3.2:
     Decimals are numbers with an integer and a fractional component.  The
     integer component has at most 12 digits; the fractional component has
     at most three digits.
-/

/- RFC text (verbatim):
RFC 9651 4.2.4:
     1.   Let type be "integer".

     2.   Let sign be 1.

     3.   Let input_number be an empty string.

     4.   If the first character of input_string is "-", consume it and
          set sign to -1.
-/

/- RFC text (verbatim):
RFC 9651 4.2.4:
     7.   While input_string is not empty:

          1.  Let char be the result of consuming the first character of
              input_string.

          2.  If char is a DIGIT, append it to input_number.

          3.  Else, if type is "integer" and char is ".":

              1.  If input_number contains more than 12 characters, fail
                  parsing.

              2.  Otherwise, append char to input_number and set type to
                  "decimal".

          4.  Otherwise, prepend char to input_string, and exit the loop.

          5.  If type is "integer" and input_number contains more than 15
              characters, fail parsing.

          6.  If type is "decimal" and input_number contains more than 16
              characters, fail parsing.

     8.   If type is "integer":

          1.  Let output_number be an Integer that is the result of
              parsing input_number as an integer.

     9.   Otherwise:

          1.  If the final character of input_number is ".", fail parsing.

          2.  If the number of characters after "." in input_number is
              greater than three, fail parsing.

          3.  Let output_number be a Decimal that is the result of parsing
              input_number as a decimal number.
-/

/- RFC text (verbatim):
RFC 9651 4.2.4:
  4.2.4.  Parsing an Integer or Decimal

     Given an ASCII string as input_string, return an Integer or Decimal.
     input_string is modified to remove the parsed value.

     NOTE: This algorithm parses both Integers (Section 3.3.1) and
     Decimals (Section 3.3.2), and returns the corresponding structure.

     1.   Let type be "integer".

     2.   Let sign be 1.

     3.   Let input_number be an empty string.

     4.   If the first character of input_string is "-", consume it and
          set sign to -1.

     5.   If input_string is empty, there is an empty integer; fail
          parsing.

     6.   If the first character of input_string is not a DIGIT, fail
          parsing.

     7.   While input_string is not empty:

          1.  Let char be the result of consuming the first character of
              input_string.

          2.  If char is a DIGIT, append it to input_number.

          3.  Else, if type is "integer" and char is ".":

              1.  If input_number contains more than 12 characters, fail
                  parsing.

              2.  Otherwise, append char to input_number and set type to
                  "decimal".

          4.  Otherwise, prepend char to input_string, and exit the loop.

          5.  If type is "integer" and input_number contains more than 15
              characters, fail parsing.

          6.  If type is "decimal" and input_number contains more than 16
              characters, fail parsing.

     8.   If type is "integer":

          1.  Let output_number be an Integer that is the result of
              parsing input_number as an integer.

     9.   Otherwise:

          1.  If the final character of input_number is ".", fail parsing.

          2.  If the number of characters after "." in input_number is
              greater than three, fail parsing.

          3.  Let output_number be a Decimal that is the result of parsing
              input_number as a decimal number.

     10.  Let output_number be the product of output_number and sign.

     11.  Return output_number.
-/

/- RFC text (verbatim):
RFC 9651 4.2.5:
  4.2.5.  Parsing a String

     Given an ASCII string as input_string, return an unquoted String.
     input_string is modified to remove the parsed value.

     1.  Let output_string be an empty string.

     2.  If the first character of input_string is not DQUOTE, fail
         parsing.

     3.  Discard the first character of input_string.

     4.  While input_string is not empty:

         1.  Let char be the result of consuming the first character of
             input_string.

         2.  If char is a backslash ("\"):

             1.  If input_string is now empty, fail parsing.

             2.  Let next_char be the result of consuming the first
                 character of input_string.

             3.  If next_char is not DQUOTE or "\", fail parsing.

             4.  Append next_char to output_string.

         3.  Else, if char is DQUOTE, return output_string.

         4.  Else, if char is in the range %x00-1f or %x7f-ff (i.e., it is
             not in VCHAR or SP), fail parsing.

         5.  Else, append char to output_string.

     5.  Reached the end of input_string without finding a closing DQUOTE;
         fail parsing.
-/

/- RFC text (verbatim):
RFC 9651 4.2.10:
             2.  If octet_hex contains characters outside the range
                 %x30-39 or %x61-66 (i.e., it is not in 0-9 or lowercase
                 a-f), fail parsing.

             3.  Let octet be the result of hex decoding octet_hex
                 (Section 8 of [RFC4648]).
-/

/- RFC text (verbatim):
RFC 9651 4.2.10:
  4.2.10.  Parsing a Display String

     Given an ASCII string as input_string, return a sequence of Unicode
     code points. input_string is modified to remove the parsed value.

     1.  If the first two characters of input_string are not "%" followed
         by DQUOTE, fail parsing.

     2.  Discard the first two characters of input_string.

     3.  Let byte_array be an empty byte array.

     4.  While input_string is not empty:

         1.  Let char be the result of consuming the first character of
             input_string.

         2.  If char is in the range %x00-1f or %x7f-ff (i.e., it is not
             in VCHAR or SP), fail parsing.

         3.  If char is "%":

             1.  Let octet_hex be the result of consuming two characters
                 from input_string.  If there are not two characters, fail
                 parsing.

             2.  If octet_hex contains characters outside the range
                 %x30-39 or %x61-66 (i.e., it is not in 0-9 or lowercase
                 a-f), fail parsing.

             3.  Let octet be the result of hex decoding octet_hex
                 (Section 8 of [RFC4648]).

             4.  Append octet to byte_array.

         4.  If char is DQUOTE:

             1.  Let unicode_sequence be the result of decoding byte_array
                 as a UTF-8 string (Section 3 of [UTF8]).  Fail parsing if
                 decoding fails.

             2.  Return unicode_sequence.

         5.  Otherwise, if char is not "%" or DQUOTE:

             1.  Let byte be the result of applying ASCII encoding to
                 char.

             2.  Append byte to byte_array.

     5.  Reached the end of input_string without finding a closing DQUOTE;
         fail parsing.
-/

/- RFC text (verbatim):
RFC 9651 4.2.7:
     6.  If b64_content contains a character not included in ALPHA, DIGIT,
         "+", "/", and "=", fail parsing.

     7.  Let binary_content be the result of base64-decoding [RFC4648]
         b64_content, synthesizing padding if necessary (note the
         requirements about recipient behavior below).  If base64 decoding
         fails, parsing fails.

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
RFC 4648 4:
     The encoding process represents 24-bit groups of input bits as output
     strings of 4 encoded characters.  Proceeding from left to right, a
     24-bit input group is formed by concatenating 3 8-bit input groups.
     These 24 bits are then treated as 4 concatenated 6-bit groups, each
     of which is translated into a single character in the base 64
     alphabet.
-/

/- RFC text (verbatim):
RFC 4648 4:
     The encoding process represents 24-bit groups of input bits as output
     strings of 4 encoded characters.  Proceeding from left to right, a
     24-bit input group is formed by concatenating 3 8-bit input groups.
     These 24 bits are then treated as 4 concatenated 6-bit groups, each
     of which is translated into a single character in the base 64
     alphabet.
-/

/- RFC text (verbatim):
RFC 4648 4:
     The encoding process represents 24-bit groups of input bits as output
     strings of 4 encoded characters.  Proceeding from left to right, a
     24-bit input group is formed by concatenating 3 8-bit input groups.
     These 24 bits are then treated as 4 concatenated 6-bit groups, each
     of which is translated into a single character in the base 64
     alphabet.
-/

/- RFC text (verbatim):
RFC 9651 4.2.7:
  4.2.7.  Parsing a Byte Sequence

     Given an ASCII string as input_string, return a Byte Sequence.
     input_string is modified to remove the parsed value.

     1.  If the first character of input_string is not ":", fail parsing.

     2.  Discard the first character of input_string.

     3.  If there is not a ":" character before the end of input_string,
         fail parsing.

     4.  Let b64_content be the result of consuming content of
         input_string up to but not including the first instance of the
         character ":".

     5.  Consume the ":" character at the beginning of input_string.

     6.  If b64_content contains a character not included in ALPHA, DIGIT,
         "+", "/", and "=", fail parsing.

     7.  Let binary_content be the result of base64-decoding [RFC4648]
         b64_content, synthesizing padding if necessary (note the
         requirements about recipient behavior below).  If base64 decoding
         fails, parsing fails.

     8.  Return binary_content.

     Because some implementations of base64 do not allow rejection of
     encoded data that is not properly "=" padded (see [RFC4648],
     Section 3.2), parsers SHOULD NOT fail when "=" padding is not
     present, unless they cannot be configured to do so.

     Because some implementations of base64 do not allow rejection of
     encoded data that has non-zero pad bits (see [RFC4648], Section 3.5),
     parsers SHOULD NOT fail when non-zero pad bits are present, unless
     they cannot be configured to do so.

     This specification does not relax the requirements in Sections 3.1
     and 3.3 of [RFC4648]; therefore, parsers MUST fail on characters
     outside the base64 alphabet and on line feeds in encoded data.
-/
