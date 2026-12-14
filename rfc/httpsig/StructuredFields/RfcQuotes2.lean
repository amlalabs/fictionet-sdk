module

/-! Verbatim RFC quotes for `StructuredFields` (part 2). -/

/- RFC text (verbatim):
RFC 9651 4.2.3.1:
  4.2.3.1.  Parsing a Bare Item

     Given an ASCII string as input_string, return a bare Item.
     input_string is modified to remove the parsed value.

     1.  If the first character of input_string is a "-" or a DIGIT,
         return the result of running Parsing an Integer or Decimal
         (Section 4.2.4) with input_string.

     2.  If the first character of input_string is a DQUOTE, return the
         result of running Parsing a String (Section 4.2.5) with
         input_string.

     3.  If the first character of input_string is an ALPHA or "*", return
         the result of running Parsing a Token (Section 4.2.6) with
         input_string.

     4.  If the first character of input_string is ":", return the result
         of running Parsing a Byte Sequence (Section 4.2.7) with
         input_string.

     5.  If the first character of input_string is "?", return the result
         of running Parsing a Boolean (Section 4.2.8) with input_string.

     6.  If the first character of input_string is "@", return the result
         of running Parsing a Date (Section 4.2.9) with input_string.

     7.  If the first character of input_string is "%", return the result
         of running Parsing a Display String (Section 4.2.10) with
         input_string.

     8.  Otherwise, the item type is unrecognized; fail parsing.

RFC 9651 4.2.8:
  4.2.8.  Parsing a Boolean

     Given an ASCII string as input_string, return a Boolean. input_string
     is modified to remove the parsed value.

     1.  If the first character of input_string is not "?", fail parsing.

     2.  Discard the first character of input_string.

     3.  If the first character of input_string matches "1", discard the
         first character, and return true.

     4.  If the first character of input_string matches "0", discard the
         first character, and return false.

     5.  No value has matched; fail parsing.

RFC 9651 4.2.9:
  4.2.9.  Parsing a Date

     Given an ASCII string as input_string, return a Date. input_string is
     modified to remove the parsed value.

     1.  If the first character of input_string is not "@", fail parsing.

     2.  Discard the first character of input_string.

     3.  Let output_date be the result of running Parsing an Integer or
         Decimal (Section 4.2.4) with input_string.

     4.  If output_date is a Decimal, fail parsing.

     5.  Return output_date.
-/

/- RFC text (verbatim):
RFC 9651 4.2.3.2:
         5.  Let param_value be Boolean true.

         6.  If the first character of input_string is "=":

             1.  Consume the "=" character at the beginning of
                 input_string.

             2.  Let param_value be the result of running Parsing a Bare
                 Item (Section 4.2.3.1) with input_string.
-/

/- RFC text (verbatim):
RFC 9651 4.2.3.2:
  4.2.3.2.  Parsing Parameters

     Given an ASCII string as input_string, return an ordered map whose
     values are bare Items. input_string is modified to remove the parsed
     value.

     1.  Let parameters be an empty, ordered map.

     2.  While input_string is not empty:

         1.  If the first character of input_string is not ";", exit the
             loop.

         2.  Consume the ";" character from the beginning of input_string.

         3.  Discard any leading SP characters from input_string.

         4.  Let param_key be the result of running Parsing a Key
             (Section 4.2.3.3) with input_string.

         5.  Let param_value be Boolean true.

         6.  If the first character of input_string is "=":

             1.  Consume the "=" character at the beginning of
                 input_string.

             2.  Let param_value be the result of running Parsing a Bare
                 Item (Section 4.2.3.1) with input_string.

         7.  If parameters already contains a key param_key (comparing
             character for character), overwrite its value with
             param_value.

         8.  Otherwise, append key param_key with value param_value to
             parameters.

     3.  Return parameters.

     Note that when duplicate parameter keys are encountered, all but the
     last instance are ignored.
-/

/- RFC text (verbatim):
RFC 9651 4.2.3:
  4.2.3.  Parsing an Item

     Given an ASCII string as input_string, return a (bare_item,
     parameters) tuple. input_string is modified to remove the parsed
     value.

     1.  Let bare_item be the result of running Parsing a Bare Item
         (Section 4.2.3.1) with input_string.

     2.  Let parameters be the result of running Parsing Parameters
         (Section 4.2.3.2) with input_string.

     3.  Return the tuple (bare_item, parameters).
-/

/- RFC text (verbatim):
RFC 9651 4.2.1.2:
  4.2.1.2.  Parsing an Inner List

     Given an ASCII string as input_string, return the tuple (inner_list,
     parameters), where inner_list is an array of (bare_item, parameters)
     tuples. input_string is modified to remove the parsed value.

     1.  Consume the first character of input_string; if it is not "(",
         fail parsing.

     2.  Let inner_list be an empty array.

     3.  While input_string is not empty:

         1.  Discard any leading SP characters from input_string.

         2.  If the first character of input_string is ")":

             1.  Consume the first character of input_string.

             2.  Let parameters be the result of running Parsing
                 Parameters (Section 4.2.3.2) with input_string.

             3.  Return the tuple (inner_list, parameters).

         3.  Let item be the result of running Parsing an Item
             (Section 4.2.3) with input_string.

         4.  Append item to inner_list.

         5.  If the first character of input_string is not SP or ")", fail
             parsing.

     4.  The end of the Inner List was not found; fail parsing.
-/

/- RFC text (verbatim):
RFC 9651 4.2.1.1:
  4.2.1.1.  Parsing an Item or Inner List

     Given an ASCII string as input_string, return the tuple
     (item_or_inner_list, parameters), where item_or_inner_list can be
     either a single bare item or an array of (bare_item, parameters)
     tuples. input_string is modified to remove the parsed value.

     1.  If the first character of input_string is "(", return the result
         of running Parsing an Inner List (Section 4.2.1.2) with
         input_string.

     2.  Return the result of running Parsing an Item (Section 4.2.3) with
         input_string.
-/

/- RFC text (verbatim):
RFC 9651 4.2.2:
     1.  Let dictionary be an empty, ordered map.

     2.  While input_string is not empty:

         1.   Let this_key be the result of running Parsing a Key
              (Section 4.2.3.3) with input_string.

         2.   If the first character of input_string is "=":

              1.  Consume the first character of input_string.

              2.  Let member be the result of running Parsing an Item or
                  Inner List (Section 4.2.1.1) with input_string.

         3.   Otherwise:

              1.  Let value be Boolean true.

              2.  Let parameters be the result of running Parsing
                  Parameters (Section 4.2.3.2) with input_string.

              3.  Let member be the tuple (value, parameters).

         4.   If dictionary already contains a key this_key (comparing
              character for character), overwrite its value with member.

         5.   Otherwise, append key this_key with value member to
              dictionary.
-/

/- RFC text (verbatim):
RFC 9651 4.2.1:
  4.2.1.  Parsing a List

     Given an ASCII string as input_string, return an array of
     (item_or_inner_list, parameters) tuples. input_string is modified to
     remove the parsed value.

     1.  Let members be an empty array.

     2.  While input_string is not empty:

         1.  Append the result of running Parsing an Item or Inner List
             (Section 4.2.1.1) with input_string to members.

         2.  Discard any leading OWS characters from input_string.

         3.  If input_string is empty, return members.

         4.  Consume the first character of input_string; if it is not
             ",", fail parsing.

         5.  Discard any leading OWS characters from input_string.

         6.  If input_string is empty, there is a trailing comma; fail
             parsing.

     3.  No structured data has been found; return members (which is
         empty).

RFC 9651 4.2.2:
         6.   Discard any leading OWS characters from input_string.

         7.   If input_string is empty, return dictionary.

         8.   Consume the first character of input_string; if it is not
              ",", fail parsing.

         9.   Discard any leading OWS characters from input_string.

         10.  If input_string is empty, there is a trailing comma; fail
              parsing.

     3.  No structured data has been found; return dictionary (which is
         empty).

     Note that when duplicate Dictionary keys are encountered, all but the
     last instance are ignored.
-/

/- RFC text (verbatim):
RFC 9651 4.2:
     Given an array of bytes as input_bytes that represent the chosen
     field's field-value (which is empty if that field is not present) and
     field_type (one of "dictionary", "list", or "item"), return the
     parsed field value.

     1.  Convert input_bytes into an ASCII string input_string; if
         conversion fails, fail parsing.

     2.  Discard any leading SP characters from input_string.

     3.  If field_type is "list", let output be the result of running
         Parsing a List (Section 4.2.1) with input_string.

     4.  If field_type is "dictionary", let output be the result of
         running Parsing a Dictionary (Section 4.2.2) with input_string.

     5.  If field_type is "item", let output be the result of running
         Parsing an Item (Section 4.2.3) with input_string.

     6.  Discard any leading SP characters from input_string.

     7.  If input_string is not empty, fail parsing.

     8.  Otherwise, return output.
-/

/- RFC text (verbatim):
RFC 9651 4.2:
     1.  Convert input_bytes into an ASCII string input_string; if
         conversion fails, fail parsing.
-/

/- RFC text (verbatim):
RFC 9651 4.2:
     Given an array of bytes as input_bytes that represent the chosen
     field's field-value (which is empty if that field is not present) and
     field_type (one of "dictionary", "list", or "item"), return the
     parsed field value.
-/

/- RFC text (verbatim):
RFC 9651 4.2:
     When generating input_bytes, parsers MUST combine all field lines in
     the same section (header or trailer) that case-insensitively match
     the field name into one comma-separated field-value, as per
     Section 5.2 of [HTTP]; this assures that the entire field value is
     processed correctly.
-/

/- RFC text (verbatim):
RFC 9110 5.2:
  5.2.  Field Lines and Combined Field Value

     Field sections are composed of any number of "field lines", each with
     a "field name" (see Section 5.1) identifying the field, and a "field
     line value" that conveys data for that instance of the field.

     When a field name is only present once in a section, the combined
     "field value" for that field consists of the corresponding field line
     value.  When a field name is repeated within a section, its combined
     field value consists of the list of corresponding field line values
     within that section, concatenated in order, with each field line
     value separated by a comma.

     For example, this section:

     Example-Field: Foo, Bar
     Example-Field: Baz

     contains two field lines, both with the field name "Example-Field".
     The first field line has a field line value of "Foo, Bar", while the
     second field line value is "Baz".  The field value for "Example-
     Field" is the list "Foo, Bar, Baz".
-/

/- RFC text (verbatim):
RFC 9651 4.2:
     When generating input_bytes, parsers MUST combine all field lines in
     the same section (header or trailer) that case-insensitively match
     the field name into one comma-separated field-value, as per
     Section 5.2 of [HTTP]; this assures that the entire field value is
     processed correctly.
-/

/- RFC text (verbatim):
RFC 9651 4.2:
     When generating input_bytes, parsers MUST combine all field lines in
     the same section (header or trailer) that case-insensitively match
     the field name into one comma-separated field-value, as per
     Section 5.2 of [HTTP]; this assures that the entire field value is
     processed correctly.

     For Lists and Dictionaries, this has the effect of correctly
     concatenating all of the field's lines, as long as individual members
     of the top-level data structure are not split across multiple field
     instances.  The parsing algorithms for both types allow tab
     characters, since these might be used to combine field lines by some
     implementations.

RFC 9110 5.2:
  5.2.  Field Lines and Combined Field Value

     Field sections are composed of any number of "field lines", each with
     a "field name" (see Section 5.1) identifying the field, and a "field
     line value" that conveys data for that instance of the field.

     When a field name is only present once in a section, the combined
     "field value" for that field consists of the corresponding field line
     value.  When a field name is repeated within a section, its combined
     field value consists of the list of corresponding field line values
     within that section, concatenated in order, with each field line
     value separated by a comma.

     For example, this section:

     Example-Field: Foo, Bar
     Example-Field: Baz

     contains two field lines, both with the field name "Example-Field".
     The first field line has a field line value of "Foo, Bar", while the
     second field line value is "Baz".  The field value for "Example-
     Field" is the list "Foo, Bar, Baz".
-/

/- RFC text (verbatim):
RFC 9651 4.2:
     When generating input_bytes, parsers MUST combine all field lines in
     the same section (header or trailer) that case-insensitively match
     the field name into one comma-separated field-value, as per
     Section 5.2 of [HTTP]; this assures that the entire field value is
     processed correctly.

     For Lists and Dictionaries, this has the effect of correctly
     concatenating all of the field's lines, as long as individual members
     of the top-level data structure are not split across multiple field
     instances.  The parsing algorithms for both types allow tab
     characters, since these might be used to combine field lines by some
     implementations.

RFC 9110 5.2:
  5.2.  Field Lines and Combined Field Value

     Field sections are composed of any number of "field lines", each with
     a "field name" (see Section 5.1) identifying the field, and a "field
     line value" that conveys data for that instance of the field.

     When a field name is only present once in a section, the combined
     "field value" for that field consists of the corresponding field line
     value.  When a field name is repeated within a section, its combined
     field value consists of the list of corresponding field line values
     within that section, concatenated in order, with each field line
     value separated by a comma.

     For example, this section:

     Example-Field: Foo, Bar
     Example-Field: Baz

     contains two field lines, both with the field name "Example-Field".
     The first field line has a field line value of "Foo, Bar", while the
     second field line value is "Baz".  The field value for "Example-
     Field" is the list "Foo, Bar, Baz".
-/

/- RFC text (verbatim):
RFC 9651 4.2:
     If parsing fails, either the entire field value MUST be ignored
     (i.e., treated as if the field were not present in the section), or
     alternatively the complete HTTP message MUST be treated as malformed.
     This is intentionally strict to improve interoperability and safety,
     and field specifications that use Structured Fields are not allowed
     to loosen this requirement.

     Note that this requirement does not apply to an implementation that
     is not parsing the field; for example, an intermediary is not
     required to strip a failing field from a message before forwarding
     it.
-/

/- RFC text (verbatim):
RFC 9651 4.2:
     Parsers MAY fail when processing a field value spread across multiple
     field lines, when one of those lines does not parse as that field.
     For example, a parsing handling an Example-String field that's
     defined as an sf-string is allowed to fail when processing this field
     section:

     Example-String: "foo
     Example-String: bar"

     If parsing fails, either the entire field value MUST be ignored
     (i.e., treated as if the field were not present in the section), or
     alternatively the complete HTTP message MUST be treated as malformed.
     This is intentionally strict to improve interoperability and safety,
     and field specifications that use Structured Fields are not allowed
     to loosen this requirement.

     Note that this requirement does not apply to an implementation that
     is not parsing the field; for example, an intermediary is not
     required to strip a failing field from a message before forwarding
     it.
-/

/- RFC text (verbatim):
RFC 9651 4.2:
     Parsers MAY fail when processing a field value spread across multiple
     field lines, when one of those lines does not parse as that field.
     For example, a parsing handling an Example-String field that's
     defined as an sf-string is allowed to fail when processing this field
     section:

     Example-String: "foo
     Example-String: bar"

     If parsing fails, either the entire field value MUST be ignored
     (i.e., treated as if the field were not present in the section), or
     alternatively the complete HTTP message MUST be treated as malformed.
     This is intentionally strict to improve interoperability and safety,
     and field specifications that use Structured Fields are not allowed
     to loosen this requirement.

     Note that this requirement does not apply to an implementation that
     is not parsing the field; for example, an intermediary is not
     required to strip a failing field from a message before forwarding
     it.
-/

/- RFC text (verbatim):
RFC 9651 4.1.4:
  4.1.4.  Serializing an Integer

     Given an Integer as input_integer, return an ASCII string suitable
     for use in an HTTP field value.

     1.  If input_integer is not an integer in the range of
         -999,999,999,999,999 to 999,999,999,999,999 inclusive, fail
         serialization.

     2.  Let output be an empty string.

     3.  If input_integer is less than (but not equal to) 0, append "-" to
         output.

     4.  Append input_integer's numeric value represented in base 10 using
         only decimal digits to output.

     5.  Return output.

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
-/

/- RFC text (verbatim):
RFC 9651 4.1.4:
  4.1.4.  Serializing an Integer

     Given an Integer as input_integer, return an ASCII string suitable
     for use in an HTTP field value.

     1.  If input_integer is not an integer in the range of
         -999,999,999,999,999 to 999,999,999,999,999 inclusive, fail
         serialization.

     2.  Let output be an empty string.

     3.  If input_integer is less than (but not equal to) 0, append "-" to
         output.

     4.  Append input_integer's numeric value represented in base 10 using
         only decimal digits to output.

     5.  Return output.
-/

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
-/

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
-/
