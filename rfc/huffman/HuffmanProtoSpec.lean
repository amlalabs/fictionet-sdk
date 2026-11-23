module

public import PrefixIntProtoSpec

@[expose] public section

/-!
# HPACK string literals and the HPACK Huffman code (RFC 7541)

## MUST and MUST NOT coverage

| RFC section | Requirement | Definition |
| --- | --- | --- |
| §5.1 | Reject integers exceeding the chosen value limit. | `PrefixInt.Within`, `IntErrorApplies`, `IntDecoderCorrect` |
| §5.1 | Reject integers exceeding the chosen encoded length limit. | `PrefixInt.Within`, `IntErrorApplies`, `IntDecoderCorrect` |
| §5.2 | Reject Huffman padding longer than seven bits. | `HuffmanErrorApplies`, `HuffmanDecoderCorrect`, `StringErrorApplies` |
| §5.2 | Reject padding that is not a prefix of EOS. | `ValidPadding`, `HuffmanErrorApplies`, `HuffmanDecoderCorrect` |
| §5.2 | Reject an EOS symbol in encoded string data. | `HuffmanErrorApplies`, `HuffmanDecoderCorrect`, `StringDecoderCorrect` |

This file states, in Lean and independent of any implementation, what RFC 7541
says about string literals:

* Section 5.2, String Literal Representation: the H flag, the 7-bit-prefix
  String Length, the String Data, the Huffman encoding of the data, the padding
  rules and the three Huffman decoding errors.
* Appendix B, Huffman Code: the full code table, all 257 symbols, copied from
  the RFC text and cross-checked between its "code as bits" and "code as hex"
  columns.
* Section 5.1, Integer Representation: the String Length field is a 5.1
  integer with N = 7. The integer format, its encoder rule, its minimal form
  and its limits are the prefix-int spec's (`PrefixIntProtoSpec`); this file
  names them for any prefix size N from 1 to 8 (`PrefixSize`; every integer
  definition and contract requires it) and states the string-literal
  decoder's contract on them, including the rule that integers over an
  implementation's limits MUST be rejected.

For every part the file gives:

* the valid wire forms and their meaning, as relations
  (`HuffmanDecodesTo`, `IntRep`, `StringRep`);
* the errors a decoder must report and when each one applies
  (`HuffmanErrorApplies`, `IntErrorApplies`, `StringErrorApplies`); where more
  than one error applies, the RFC does not order them, so a decoder may report
  any one that applies;
* what an encoder may produce (`HuffmanEncodes`, `IntEncodes`,
  `StringEncodes`), with the RFC's choices left open as relations;
* a decoder and encoder contract (`HuffmanDecoderCorrect`, `IntDecoderCorrect`,
  `StringDecoderCorrect`, `...EncoderCorrect`) that an implementation is proved
  against;
* small reference functions, used to check the spec against the RFC's own
  examples in Appendix C.1, C.4 and C.6.

Facts about the Appendix B table that the RFC states or relies on (every code
fits its length, the code is prefix-free, the code is complete, EOS is 30 one
bits) are checked by `decide` below, so a transcription error in the table
fails the build.

Choices the RFC leaves open, stated as choices:

* H = 0 or H = 1: Section 5.2 defines both forms and gives no rule for picking
  one, so `StringEncodes` allows both and `StringEncoderCorrect` takes the
  encoder's pick as an argument.
* Integer limits: Section 5.1 leaves them to the implementation ("based on
  implementation constraints"), so they are a parameter (`IntLimits`); the rule
  stated is the RFC's, that anything over the chosen limits MUST be rejected.
* Redundant zero groups in an integer: the format allows them (Section 5.1,
  "It is also possible for an encoder to send a large number of zero values"),
  so `IntEncodes` allows them; `IntRepMinimal` is the form the Section 5.1
  pseudocode produces.
* Which error to report when several apply: the RFC calls each a decoding
  error and does not order them.

Left out, with reasons:

* The rest of HPACK (Sections 2 to 4 and 6: header field representations,
  the static and dynamic tables, table size updates). They are a separate
  layer that uses string literals; this file's scope is Section 5.2 and
  Appendix B as assigned, plus Section 5.1 because Section 5.2 is built on it.
* What a decoding error leads to at the HTTP/2 level (a COMPRESSION_ERROR
  connection error) is RFC 7540, not RFC 7541.
* Appendix B's note on how the code was built ("generated from statistics",
  "some tweaking to ensure that no symbol has a unique code length") describes
  the table's origin and sets no rule for encoders or decoders; the table itself
  is stated in full.
-/

namespace Fictionet.Spec.Huffman

deriving instance DecidableEq for Except

/-- An octet. -/
abbrev Byte := UInt8

/-- A bit string, most significant bit first. -/
abbrev Bits := List Bool

/-! ## Bits -/

/-- The low `len` bits of `v`, most significant bit first. RFC 7541
Appendix B: "code as bits: ... aligned on the most significant bit (MSB)". -/
def bitsOf (v len : Nat) : Bits :=
  (List.range len).reverse.map (fun i => v.testBit i)

theorem length_bitsOf (v len : Nat) : (bitsOf v len).length = len := by
  simp [bitsOf]

/-- The value of a bit string read most significant bit first. -/
def bitsVal (bs : Bits) : Nat :=
  bs.foldl (fun acc b => 2 * acc + (if b then 1 else 0)) 0

/-- The eight bits of an octet, most significant bit first. RFC 7541 Section 5.2
reads the String Data as a bit string; HPACK numbers bits from the most
significant (Section 5.1, Figures 2 and 3; Section 5.2, Figure 4). -/
def byteBits (b : Byte) : Bits := bitsOf b.toNat 8

/-- The bits of an octet string, in order. -/
def octetsBits (bs : List Byte) : Bits := bs.flatMap byteBits

/-- Cut a bit string into octets, eight bits at a time, most significant bit
first. Used only for whole octets (a length that is a multiple of 8). -/
def bitsToOctets : Bits → List Byte
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      UInt8.ofNat (bitsVal [b0, b1, b2, b3, b4, b5, b6, b7]) :: bitsToOctets rest
  | _ => []

/-! ## The Huffman code (RFC 7541 Appendix B) -/

/-- A symbol of the Huffman code: an octet value 0 to 255, or EOS (256).
RFC 7541 Appendix B: "sym: ... the decimal value of an octet ... A specific
symbol, "EOS", is used to indicate the end of a string literal." -/
abbrev Sym := Fin 257

/-- The EOS symbol. RFC 7541 Appendix B, row "EOS (256)". -/
def eos : Sym := 256

/- RFC 7541 Appendix B, verbatim:

   The following Huffman code is used when encoding string literals with
   a Huffman coding (see Section 5.2).

   This Huffman code was generated from statistics obtained on a large
   sample of HTTP headers.  It is a canonical Huffman code (see
   [CANONICAL]) with some tweaking to ensure that no symbol has a unique
   code length.

   Each row in the table defines the code used to represent a symbol:

   sym:  The symbol to be represented.  It is the decimal value of an
      octet, possibly prepended with its ASCII representation.  A
      specific symbol, "EOS", is used to indicate the end of a string
      literal.

   code as bits:  The Huffman code for the symbol represented as a
      base-2 integer, aligned on the most significant bit (MSB).

   code as hex:  The Huffman code for the symbol, represented as a
      hexadecimal integer, aligned on the least significant bit (LSB).

   len:  The number of bits for the code representing the symbol.

   As an example, the code for the symbol 47 (corresponding to the ASCII
   character "/") consists in the 6 bits "0", "1", "1", "0", "0", "0".
   This corresponds to the value 0x18 (in hexadecimal) encoded in 6
   bits.

                                                        code
                          code as bits                 as hex   len
        sym              aligned to MSB                aligned   in
                                                       to LSB   bits
       (  0)  |11111111|11000                             1ff8  [13]
       (  1)  |11111111|11111111|1011000                7fffd8  [23]
       (  2)  |11111111|11111111|11111110|0010         fffffe2  [28]
       (  3)  |11111111|11111111|11111110|0011         fffffe3  [28]
       (  4)  |11111111|11111111|11111110|0100         fffffe4  [28]
       (  5)  |11111111|11111111|11111110|0101         fffffe5  [28]
       (  6)  |11111111|11111111|11111110|0110         fffffe6  [28]
       (  7)  |11111111|11111111|11111110|0111         fffffe7  [28]
       (  8)  |11111111|11111111|11111110|1000         fffffe8  [28]
       (  9)  |11111111|11111111|11101010               ffffea  [24]
       ( 10)  |11111111|11111111|11111111|111100      3ffffffc  [30]
       ( 11)  |11111111|11111111|11111110|1001         fffffe9  [28]
       ( 12)  |11111111|11111111|11111110|1010         fffffea  [28]
       ( 13)  |11111111|11111111|11111111|111101      3ffffffd  [30]
       ( 14)  |11111111|11111111|11111110|1011         fffffeb  [28]
       ( 15)  |11111111|11111111|11111110|1100         fffffec  [28]
       ( 16)  |11111111|11111111|11111110|1101         fffffed  [28]
       ( 17)  |11111111|11111111|11111110|1110         fffffee  [28]
       ( 18)  |11111111|11111111|11111110|1111         fffffef  [28]
       ( 19)  |11111111|11111111|11111111|0000         ffffff0  [28]
       ( 20)  |11111111|11111111|11111111|0001         ffffff1  [28]
       ( 21)  |11111111|11111111|11111111|0010         ffffff2  [28]
       ( 22)  |11111111|11111111|11111111|111110      3ffffffe  [30]
       ( 23)  |11111111|11111111|11111111|0011         ffffff3  [28]
       ( 24)  |11111111|11111111|11111111|0100         ffffff4  [28]
       ( 25)  |11111111|11111111|11111111|0101         ffffff5  [28]
       ( 26)  |11111111|11111111|11111111|0110         ffffff6  [28]
       ( 27)  |11111111|11111111|11111111|0111         ffffff7  [28]
       ( 28)  |11111111|11111111|11111111|1000         ffffff8  [28]
       ( 29)  |11111111|11111111|11111111|1001         ffffff9  [28]
       ( 30)  |11111111|11111111|11111111|1010         ffffffa  [28]
       ( 31)  |11111111|11111111|11111111|1011         ffffffb  [28]
   ' ' ( 32)  |010100                                       14  [ 6]
   '!' ( 33)  |11111110|00                                 3f8  [10]
   '"' ( 34)  |11111110|01                                 3f9  [10]
   '#' ( 35)  |11111111|1010                               ffa  [12]
   '$' ( 36)  |11111111|11001                             1ff9  [13]
   '%' ( 37)  |010101                                       15  [ 6]
   '&' ( 38)  |11111000                                     f8  [ 8]
   ''' ( 39)  |11111111|010                                7fa  [11]
   '(' ( 40)  |11111110|10                                 3fa  [10]
   ')' ( 41)  |11111110|11                                 3fb  [10]
   '*' ( 42)  |11111001                                     f9  [ 8]
   '+' ( 43)  |11111111|011                                7fb  [11]
   ',' ( 44)  |11111010                                     fa  [ 8]
   '-' ( 45)  |010110                                       16  [ 6]
   '.' ( 46)  |010111                                       17  [ 6]
   '/' ( 47)  |011000                                       18  [ 6]
   '0' ( 48)  |00000                                         0  [ 5]
   '1' ( 49)  |00001                                         1  [ 5]
   '2' ( 50)  |00010                                         2  [ 5]
   '3' ( 51)  |011001                                       19  [ 6]
   '4' ( 52)  |011010                                       1a  [ 6]
   '5' ( 53)  |011011                                       1b  [ 6]
   '6' ( 54)  |011100                                       1c  [ 6]
   '7' ( 55)  |011101                                       1d  [ 6]
   '8' ( 56)  |011110                                       1e  [ 6]
   '9' ( 57)  |011111                                       1f  [ 6]
   ':' ( 58)  |1011100                                      5c  [ 7]
   ';' ( 59)  |11111011                                     fb  [ 8]
   '<' ( 60)  |11111111|1111100                           7ffc  [15]
   '=' ( 61)  |100000                                       20  [ 6]
   '>' ( 62)  |11111111|1011                               ffb  [12]
   '?' ( 63)  |11111111|00                                 3fc  [10]
   '@' ( 64)  |11111111|11010                             1ffa  [13]
   'A' ( 65)  |100001                                       21  [ 6]
   'B' ( 66)  |1011101                                      5d  [ 7]
   'C' ( 67)  |1011110                                      5e  [ 7]
   'D' ( 68)  |1011111                                      5f  [ 7]
   'E' ( 69)  |1100000                                      60  [ 7]
   'F' ( 70)  |1100001                                      61  [ 7]
   'G' ( 71)  |1100010                                      62  [ 7]
   'H' ( 72)  |1100011                                      63  [ 7]
   'I' ( 73)  |1100100                                      64  [ 7]
   'J' ( 74)  |1100101                                      65  [ 7]
   'K' ( 75)  |1100110                                      66  [ 7]
   'L' ( 76)  |1100111                                      67  [ 7]
   'M' ( 77)  |1101000                                      68  [ 7]
   'N' ( 78)  |1101001                                      69  [ 7]
   'O' ( 79)  |1101010                                      6a  [ 7]
   'P' ( 80)  |1101011                                      6b  [ 7]
   'Q' ( 81)  |1101100                                      6c  [ 7]
   'R' ( 82)  |1101101                                      6d  [ 7]
   'S' ( 83)  |1101110                                      6e  [ 7]
   'T' ( 84)  |1101111                                      6f  [ 7]
   'U' ( 85)  |1110000                                      70  [ 7]
   'V' ( 86)  |1110001                                      71  [ 7]
   'W' ( 87)  |1110010                                      72  [ 7]
   'X' ( 88)  |11111100                                     fc  [ 8]
   'Y' ( 89)  |1110011                                      73  [ 7]
   'Z' ( 90)  |11111101                                     fd  [ 8]
   '[' ( 91)  |11111111|11011                             1ffb  [13]
   '\' ( 92)  |11111111|11111110|000                     7fff0  [19]
   ']' ( 93)  |11111111|11100                             1ffc  [13]
   '^' ( 94)  |11111111|111100                            3ffc  [14]
   '_' ( 95)  |100010                                       22  [ 6]
   '`' ( 96)  |11111111|1111101                           7ffd  [15]
   'a' ( 97)  |00011                                         3  [ 5]
   'b' ( 98)  |100011                                       23  [ 6]
   'c' ( 99)  |00100                                         4  [ 5]
   'd' (100)  |100100                                       24  [ 6]
   'e' (101)  |00101                                         5  [ 5]
   'f' (102)  |100101                                       25  [ 6]
   'g' (103)  |100110                                       26  [ 6]
   'h' (104)  |100111                                       27  [ 6]
   'i' (105)  |00110                                         6  [ 5]
   'j' (106)  |1110100                                      74  [ 7]
   'k' (107)  |1110101                                      75  [ 7]
   'l' (108)  |101000                                       28  [ 6]
   'm' (109)  |101001                                       29  [ 6]
   'n' (110)  |101010                                       2a  [ 6]
   'o' (111)  |00111                                         7  [ 5]
   'p' (112)  |101011                                       2b  [ 6]
   'q' (113)  |1110110                                      76  [ 7]
   'r' (114)  |101100                                       2c  [ 6]
   's' (115)  |01000                                         8  [ 5]
   't' (116)  |01001                                         9  [ 5]
   'u' (117)  |101101                                       2d  [ 6]
   'v' (118)  |1110111                                      77  [ 7]
   'w' (119)  |1111000                                      78  [ 7]
   'x' (120)  |1111001                                      79  [ 7]
   'y' (121)  |1111010                                      7a  [ 7]
   'z' (122)  |1111011                                      7b  [ 7]
   '{' (123)  |11111111|1111110                           7ffe  [15]
   '|' (124)  |11111111|100                                7fc  [11]
   '}' (125)  |11111111|111101                            3ffd  [14]
   '~' (126)  |11111111|11101                             1ffd  [13]
       (127)  |11111111|11111111|11111111|1100         ffffffc  [28]
       (128)  |11111111|11111110|0110                    fffe6  [20]
       (129)  |11111111|11111111|010010                 3fffd2  [22]
       (130)  |11111111|11111110|0111                    fffe7  [20]
       (131)  |11111111|11111110|1000                    fffe8  [20]
       (132)  |11111111|11111111|010011                 3fffd3  [22]
       (133)  |11111111|11111111|010100                 3fffd4  [22]
       (134)  |11111111|11111111|010101                 3fffd5  [22]
       (135)  |11111111|11111111|1011001                7fffd9  [23]
       (136)  |11111111|11111111|010110                 3fffd6  [22]
       (137)  |11111111|11111111|1011010                7fffda  [23]
       (138)  |11111111|11111111|1011011                7fffdb  [23]
       (139)  |11111111|11111111|1011100                7fffdc  [23]
       (140)  |11111111|11111111|1011101                7fffdd  [23]
       (141)  |11111111|11111111|1011110                7fffde  [23]
       (142)  |11111111|11111111|11101011               ffffeb  [24]
       (143)  |11111111|11111111|1011111                7fffdf  [23]
       (144)  |11111111|11111111|11101100               ffffec  [24]
       (145)  |11111111|11111111|11101101               ffffed  [24]
       (146)  |11111111|11111111|010111                 3fffd7  [22]
       (147)  |11111111|11111111|1100000                7fffe0  [23]
       (148)  |11111111|11111111|11101110               ffffee  [24]
       (149)  |11111111|11111111|1100001                7fffe1  [23]
       (150)  |11111111|11111111|1100010                7fffe2  [23]
       (151)  |11111111|11111111|1100011                7fffe3  [23]
       (152)  |11111111|11111111|1100100                7fffe4  [23]
       (153)  |11111111|11111110|11100                  1fffdc  [21]
       (154)  |11111111|11111111|011000                 3fffd8  [22]
       (155)  |11111111|11111111|1100101                7fffe5  [23]
       (156)  |11111111|11111111|011001                 3fffd9  [22]
       (157)  |11111111|11111111|1100110                7fffe6  [23]
       (158)  |11111111|11111111|1100111                7fffe7  [23]
       (159)  |11111111|11111111|11101111               ffffef  [24]
       (160)  |11111111|11111111|011010                 3fffda  [22]
       (161)  |11111111|11111110|11101                  1fffdd  [21]
       (162)  |11111111|11111110|1001                    fffe9  [20]
       (163)  |11111111|11111111|011011                 3fffdb  [22]
       (164)  |11111111|11111111|011100                 3fffdc  [22]
       (165)  |11111111|11111111|1101000                7fffe8  [23]
       (166)  |11111111|11111111|1101001                7fffe9  [23]
       (167)  |11111111|11111110|11110                  1fffde  [21]
       (168)  |11111111|11111111|1101010                7fffea  [23]
       (169)  |11111111|11111111|011101                 3fffdd  [22]
       (170)  |11111111|11111111|011110                 3fffde  [22]
       (171)  |11111111|11111111|11110000               fffff0  [24]
       (172)  |11111111|11111110|11111                  1fffdf  [21]
       (173)  |11111111|11111111|011111                 3fffdf  [22]
       (174)  |11111111|11111111|1101011                7fffeb  [23]
       (175)  |11111111|11111111|1101100                7fffec  [23]
       (176)  |11111111|11111111|00000                  1fffe0  [21]
       (177)  |11111111|11111111|00001                  1fffe1  [21]
       (178)  |11111111|11111111|100000                 3fffe0  [22]
       (179)  |11111111|11111111|00010                  1fffe2  [21]
       (180)  |11111111|11111111|1101101                7fffed  [23]
       (181)  |11111111|11111111|100001                 3fffe1  [22]
       (182)  |11111111|11111111|1101110                7fffee  [23]
       (183)  |11111111|11111111|1101111                7fffef  [23]
       (184)  |11111111|11111110|1010                    fffea  [20]
       (185)  |11111111|11111111|100010                 3fffe2  [22]
       (186)  |11111111|11111111|100011                 3fffe3  [22]
       (187)  |11111111|11111111|100100                 3fffe4  [22]
       (188)  |11111111|11111111|1110000                7ffff0  [23]
       (189)  |11111111|11111111|100101                 3fffe5  [22]
       (190)  |11111111|11111111|100110                 3fffe6  [22]
       (191)  |11111111|11111111|1110001                7ffff1  [23]
       (192)  |11111111|11111111|11111000|00           3ffffe0  [26]
       (193)  |11111111|11111111|11111000|01           3ffffe1  [26]
       (194)  |11111111|11111110|1011                    fffeb  [20]
       (195)  |11111111|11111110|001                     7fff1  [19]
       (196)  |11111111|11111111|100111                 3fffe7  [22]
       (197)  |11111111|11111111|1110010                7ffff2  [23]
       (198)  |11111111|11111111|101000                 3fffe8  [22]
       (199)  |11111111|11111111|11110110|0            1ffffec  [25]
       (200)  |11111111|11111111|11111000|10           3ffffe2  [26]
       (201)  |11111111|11111111|11111000|11           3ffffe3  [26]
       (202)  |11111111|11111111|11111001|00           3ffffe4  [26]
       (203)  |11111111|11111111|11111011|110          7ffffde  [27]
       (204)  |11111111|11111111|11111011|111          7ffffdf  [27]
       (205)  |11111111|11111111|11111001|01           3ffffe5  [26]
       (206)  |11111111|11111111|11110001               fffff1  [24]
       (207)  |11111111|11111111|11110110|1            1ffffed  [25]
       (208)  |11111111|11111110|010                     7fff2  [19]
       (209)  |11111111|11111111|00011                  1fffe3  [21]
       (210)  |11111111|11111111|11111001|10           3ffffe6  [26]
       (211)  |11111111|11111111|11111100|000          7ffffe0  [27]
       (212)  |11111111|11111111|11111100|001          7ffffe1  [27]
       (213)  |11111111|11111111|11111001|11           3ffffe7  [26]
       (214)  |11111111|11111111|11111100|010          7ffffe2  [27]
       (215)  |11111111|11111111|11110010               fffff2  [24]
       (216)  |11111111|11111111|00100                  1fffe4  [21]
       (217)  |11111111|11111111|00101                  1fffe5  [21]
       (218)  |11111111|11111111|11111010|00           3ffffe8  [26]
       (219)  |11111111|11111111|11111010|01           3ffffe9  [26]
       (220)  |11111111|11111111|11111111|1101         ffffffd  [28]
       (221)  |11111111|11111111|11111100|011          7ffffe3  [27]
       (222)  |11111111|11111111|11111100|100          7ffffe4  [27]
       (223)  |11111111|11111111|11111100|101          7ffffe5  [27]
       (224)  |11111111|11111110|1100                    fffec  [20]
       (225)  |11111111|11111111|11110011               fffff3  [24]
       (226)  |11111111|11111110|1101                    fffed  [20]
       (227)  |11111111|11111111|00110                  1fffe6  [21]
       (228)  |11111111|11111111|101001                 3fffe9  [22]
       (229)  |11111111|11111111|00111                  1fffe7  [21]
       (230)  |11111111|11111111|01000                  1fffe8  [21]
       (231)  |11111111|11111111|1110011                7ffff3  [23]
       (232)  |11111111|11111111|101010                 3fffea  [22]
       (233)  |11111111|11111111|101011                 3fffeb  [22]
       (234)  |11111111|11111111|11110111|0            1ffffee  [25]
       (235)  |11111111|11111111|11110111|1            1ffffef  [25]
       (236)  |11111111|11111111|11110100               fffff4  [24]
       (237)  |11111111|11111111|11110101               fffff5  [24]
       (238)  |11111111|11111111|11111010|10           3ffffea  [26]
       (239)  |11111111|11111111|1110100                7ffff4  [23]
       (240)  |11111111|11111111|11111010|11           3ffffeb  [26]
       (241)  |11111111|11111111|11111100|110          7ffffe6  [27]
       (242)  |11111111|11111111|11111011|00           3ffffec  [26]
       (243)  |11111111|11111111|11111011|01           3ffffed  [26]
       (244)  |11111111|11111111|11111100|111          7ffffe7  [27]
       (245)  |11111111|11111111|11111101|000          7ffffe8  [27]
       (246)  |11111111|11111111|11111101|001          7ffffe9  [27]
       (247)  |11111111|11111111|11111101|010          7ffffea  [27]
       (248)  |11111111|11111111|11111101|011          7ffffeb  [27]
       (249)  |11111111|11111111|11111111|1110         ffffffe  [28]
       (250)  |11111111|11111111|11111101|100          7ffffec  [27]
       (251)  |11111111|11111111|11111101|101          7ffffed  [27]
       (252)  |11111111|11111111|11111101|110          7ffffee  [27]
       (253)  |11111111|11111111|11111101|111          7ffffef  [27]
       (254)  |11111111|11111111|11111110|000          7fffff0  [27]
       (255)  |11111111|11111111|11111011|10           3ffffee  [26]
   EOS (256)  |11111111|11111111|11111111|111111      3fffffff  [30]
-/

/-- RFC 7541 Appendix B, the Huffman code table. Entry `i` is the code of
symbol `i` as `(code as hex aligned to LSB, len in bits)`. Copied from the RFC
text; every row's "code as bits" column was checked against its "code as hex"
column when this table was made. -/
def codeTable : List (Nat × Nat) := [
  (0x1ff8, 13),  -- 0
  (0x7fffd8, 23),  -- 1
  (0xfffffe2, 28),  -- 2
  (0xfffffe3, 28),  -- 3
  (0xfffffe4, 28),  -- 4
  (0xfffffe5, 28),  -- 5
  (0xfffffe6, 28),  -- 6
  (0xfffffe7, 28),  -- 7
  (0xfffffe8, 28),  -- 8
  (0xffffea, 24),  -- 9
  (0x3ffffffc, 30),  -- 10
  (0xfffffe9, 28),  -- 11
  (0xfffffea, 28),  -- 12
  (0x3ffffffd, 30),  -- 13
  (0xfffffeb, 28),  -- 14
  (0xfffffec, 28),  -- 15
  (0xfffffed, 28),  -- 16
  (0xfffffee, 28),  -- 17
  (0xfffffef, 28),  -- 18
  (0xffffff0, 28),  -- 19
  (0xffffff1, 28),  -- 20
  (0xffffff2, 28),  -- 21
  (0x3ffffffe, 30),  -- 22
  (0xffffff3, 28),  -- 23
  (0xffffff4, 28),  -- 24
  (0xffffff5, 28),  -- 25
  (0xffffff6, 28),  -- 26
  (0xffffff7, 28),  -- 27
  (0xffffff8, 28),  -- 28
  (0xffffff9, 28),  -- 29
  (0xffffffa, 28),  -- 30
  (0xffffffb, 28),  -- 31
  (0x14, 6),  -- 32
  (0x3f8, 10),  -- 33
  (0x3f9, 10),  -- 34
  (0xffa, 12),  -- 35
  (0x1ff9, 13),  -- 36
  (0x15, 6),  -- 37
  (0xf8, 8),  -- 38
  (0x7fa, 11),  -- 39
  (0x3fa, 10),  -- 40
  (0x3fb, 10),  -- 41
  (0xf9, 8),  -- 42
  (0x7fb, 11),  -- 43
  (0xfa, 8),  -- 44
  (0x16, 6),  -- 45
  (0x17, 6),  -- 46
  (0x18, 6),  -- 47
  (0x0, 5),  -- 48
  (0x1, 5),  -- 49
  (0x2, 5),  -- 50
  (0x19, 6),  -- 51
  (0x1a, 6),  -- 52
  (0x1b, 6),  -- 53
  (0x1c, 6),  -- 54
  (0x1d, 6),  -- 55
  (0x1e, 6),  -- 56
  (0x1f, 6),  -- 57
  (0x5c, 7),  -- 58
  (0xfb, 8),  -- 59
  (0x7ffc, 15),  -- 60
  (0x20, 6),  -- 61
  (0xffb, 12),  -- 62
  (0x3fc, 10),  -- 63
  (0x1ffa, 13),  -- 64
  (0x21, 6),  -- 65
  (0x5d, 7),  -- 66
  (0x5e, 7),  -- 67
  (0x5f, 7),  -- 68
  (0x60, 7),  -- 69
  (0x61, 7),  -- 70
  (0x62, 7),  -- 71
  (0x63, 7),  -- 72
  (0x64, 7),  -- 73
  (0x65, 7),  -- 74
  (0x66, 7),  -- 75
  (0x67, 7),  -- 76
  (0x68, 7),  -- 77
  (0x69, 7),  -- 78
  (0x6a, 7),  -- 79
  (0x6b, 7),  -- 80
  (0x6c, 7),  -- 81
  (0x6d, 7),  -- 82
  (0x6e, 7),  -- 83
  (0x6f, 7),  -- 84
  (0x70, 7),  -- 85
  (0x71, 7),  -- 86
  (0x72, 7),  -- 87
  (0xfc, 8),  -- 88
  (0x73, 7),  -- 89
  (0xfd, 8),  -- 90
  (0x1ffb, 13),  -- 91
  (0x7fff0, 19),  -- 92
  (0x1ffc, 13),  -- 93
  (0x3ffc, 14),  -- 94
  (0x22, 6),  -- 95
  (0x7ffd, 15),  -- 96
  (0x3, 5),  -- 97
  (0x23, 6),  -- 98
  (0x4, 5),  -- 99
  (0x24, 6),  -- 100
  (0x5, 5),  -- 101
  (0x25, 6),  -- 102
  (0x26, 6),  -- 103
  (0x27, 6),  -- 104
  (0x6, 5),  -- 105
  (0x74, 7),  -- 106
  (0x75, 7),  -- 107
  (0x28, 6),  -- 108
  (0x29, 6),  -- 109
  (0x2a, 6),  -- 110
  (0x7, 5),  -- 111
  (0x2b, 6),  -- 112
  (0x76, 7),  -- 113
  (0x2c, 6),  -- 114
  (0x8, 5),  -- 115
  (0x9, 5),  -- 116
  (0x2d, 6),  -- 117
  (0x77, 7),  -- 118
  (0x78, 7),  -- 119
  (0x79, 7),  -- 120
  (0x7a, 7),  -- 121
  (0x7b, 7),  -- 122
  (0x7ffe, 15),  -- 123
  (0x7fc, 11),  -- 124
  (0x3ffd, 14),  -- 125
  (0x1ffd, 13),  -- 126
  (0xffffffc, 28),  -- 127
  (0xfffe6, 20),  -- 128
  (0x3fffd2, 22),  -- 129
  (0xfffe7, 20),  -- 130
  (0xfffe8, 20),  -- 131
  (0x3fffd3, 22),  -- 132
  (0x3fffd4, 22),  -- 133
  (0x3fffd5, 22),  -- 134
  (0x7fffd9, 23),  -- 135
  (0x3fffd6, 22),  -- 136
  (0x7fffda, 23),  -- 137
  (0x7fffdb, 23),  -- 138
  (0x7fffdc, 23),  -- 139
  (0x7fffdd, 23),  -- 140
  (0x7fffde, 23),  -- 141
  (0xffffeb, 24),  -- 142
  (0x7fffdf, 23),  -- 143
  (0xffffec, 24),  -- 144
  (0xffffed, 24),  -- 145
  (0x3fffd7, 22),  -- 146
  (0x7fffe0, 23),  -- 147
  (0xffffee, 24),  -- 148
  (0x7fffe1, 23),  -- 149
  (0x7fffe2, 23),  -- 150
  (0x7fffe3, 23),  -- 151
  (0x7fffe4, 23),  -- 152
  (0x1fffdc, 21),  -- 153
  (0x3fffd8, 22),  -- 154
  (0x7fffe5, 23),  -- 155
  (0x3fffd9, 22),  -- 156
  (0x7fffe6, 23),  -- 157
  (0x7fffe7, 23),  -- 158
  (0xffffef, 24),  -- 159
  (0x3fffda, 22),  -- 160
  (0x1fffdd, 21),  -- 161
  (0xfffe9, 20),  -- 162
  (0x3fffdb, 22),  -- 163
  (0x3fffdc, 22),  -- 164
  (0x7fffe8, 23),  -- 165
  (0x7fffe9, 23),  -- 166
  (0x1fffde, 21),  -- 167
  (0x7fffea, 23),  -- 168
  (0x3fffdd, 22),  -- 169
  (0x3fffde, 22),  -- 170
  (0xfffff0, 24),  -- 171
  (0x1fffdf, 21),  -- 172
  (0x3fffdf, 22),  -- 173
  (0x7fffeb, 23),  -- 174
  (0x7fffec, 23),  -- 175
  (0x1fffe0, 21),  -- 176
  (0x1fffe1, 21),  -- 177
  (0x3fffe0, 22),  -- 178
  (0x1fffe2, 21),  -- 179
  (0x7fffed, 23),  -- 180
  (0x3fffe1, 22),  -- 181
  (0x7fffee, 23),  -- 182
  (0x7fffef, 23),  -- 183
  (0xfffea, 20),  -- 184
  (0x3fffe2, 22),  -- 185
  (0x3fffe3, 22),  -- 186
  (0x3fffe4, 22),  -- 187
  (0x7ffff0, 23),  -- 188
  (0x3fffe5, 22),  -- 189
  (0x3fffe6, 22),  -- 190
  (0x7ffff1, 23),  -- 191
  (0x3ffffe0, 26),  -- 192
  (0x3ffffe1, 26),  -- 193
  (0xfffeb, 20),  -- 194
  (0x7fff1, 19),  -- 195
  (0x3fffe7, 22),  -- 196
  (0x7ffff2, 23),  -- 197
  (0x3fffe8, 22),  -- 198
  (0x1ffffec, 25),  -- 199
  (0x3ffffe2, 26),  -- 200
  (0x3ffffe3, 26),  -- 201
  (0x3ffffe4, 26),  -- 202
  (0x7ffffde, 27),  -- 203
  (0x7ffffdf, 27),  -- 204
  (0x3ffffe5, 26),  -- 205
  (0xfffff1, 24),  -- 206
  (0x1ffffed, 25),  -- 207
  (0x7fff2, 19),  -- 208
  (0x1fffe3, 21),  -- 209
  (0x3ffffe6, 26),  -- 210
  (0x7ffffe0, 27),  -- 211
  (0x7ffffe1, 27),  -- 212
  (0x3ffffe7, 26),  -- 213
  (0x7ffffe2, 27),  -- 214
  (0xfffff2, 24),  -- 215
  (0x1fffe4, 21),  -- 216
  (0x1fffe5, 21),  -- 217
  (0x3ffffe8, 26),  -- 218
  (0x3ffffe9, 26),  -- 219
  (0xffffffd, 28),  -- 220
  (0x7ffffe3, 27),  -- 221
  (0x7ffffe4, 27),  -- 222
  (0x7ffffe5, 27),  -- 223
  (0xfffec, 20),  -- 224
  (0xfffff3, 24),  -- 225
  (0xfffed, 20),  -- 226
  (0x1fffe6, 21),  -- 227
  (0x3fffe9, 22),  -- 228
  (0x1fffe7, 21),  -- 229
  (0x1fffe8, 21),  -- 230
  (0x7ffff3, 23),  -- 231
  (0x3fffea, 22),  -- 232
  (0x3fffeb, 22),  -- 233
  (0x1ffffee, 25),  -- 234
  (0x1ffffef, 25),  -- 235
  (0xfffff4, 24),  -- 236
  (0xfffff5, 24),  -- 237
  (0x3ffffea, 26),  -- 238
  (0x7ffff4, 23),  -- 239
  (0x3ffffeb, 26),  -- 240
  (0x7ffffe6, 27),  -- 241
  (0x3ffffec, 26),  -- 242
  (0x3ffffed, 26),  -- 243
  (0x7ffffe7, 27),  -- 244
  (0x7ffffe8, 27),  -- 245
  (0x7ffffe9, 27),  -- 246
  (0x7ffffea, 27),  -- 247
  (0x7ffffeb, 27),  -- 248
  (0xffffffe, 28),  -- 249
  (0x7ffffec, 27),  -- 250
  (0x7ffffed, 27),  -- 251
  (0x7ffffee, 27),  -- 252
  (0x7ffffef, 27),  -- 253
  (0x7fffff0, 27),  -- 254
  (0x3ffffee, 26),  -- 255
  (0x3fffffff, 30)  -- 256
]

/-- The code of a symbol, `(value, length)`. RFC 7541 Appendix B. -/
def code (s : Sym) : Nat × Nat := codeTable.getD s.val (0, 0)

/-- The code of a symbol as bits. RFC 7541 Appendix B, "code as bits". -/
def symBits (s : Sym) : Bits := bitsOf (code s).1 (code s).2

/-- The symbol for an octet: symbol `n` is octet value `n`. RFC 7541
Appendix B, "sym: ... the decimal value of an octet". -/
def octetSym (b : Byte) : Sym := ⟨b.toNat, by have := b.toNat_lt; omega⟩

/-- The bits of a sequence of symbols: "the bitwise concatenation of the codes"
(RFC 7541 Section 5.2). -/
def symsBits (ss : List Sym) : Bits := ss.flatMap symBits

/-- The Huffman encoding of an octet string, before padding. RFC 7541
Section 5.2: "The encoded data is the bitwise concatenation of the codes
corresponding to each octet of the string literal." -/
def huffBits (s : List Byte) : Bits := symsBits (s.map octetSym)

/-! ### Checks on the table

These are facts about Appendix B. They are checked by evaluation, so a
mistyped row breaks the build. -/

/-- Appendix B has 257 rows, symbols 0 to 256. -/
theorem codeTable_length : codeTable.length = 257 := by decide +kernel

/-- Every code value fits in its length, and lengths run from 5 to 30 bits
(the shortest and longest "len in bits" in Appendix B). -/
theorem codeTable_wellFormed :
    codeTable.all (fun (c, l) => 5 ≤ l && l ≤ 30 && c < 2 ^ l) = true := by decide +kernel

/-- EOS is 30 one bits. RFC 7541 Appendix B, row
`EOS (256) |11111111|11111111|11111111|111111 3fffffff [30]`. -/
theorem eos_code : code eos = (0x3fffffff, 30) := by decide +kernel

/-- Every symbol's code value fits in its length. -/
theorem code_lt (s : Sym) : (code s).1 < 2 ^ (code s).2 := by
  have h : (List.finRange 257).all (fun s => decide ((code s).1 < 2 ^ (code s).2)) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at h
  exact h s

/-- Bit `i` of `bitsOf v len`, counted from the most significant end, is bit
`len - 1 - i` of `v`. -/
theorem getElem_bitsOf (v len i : Nat) (hi : i < (bitsOf v len).length) :
    (bitsOf v len)[i] = v.testBit (len - 1 - i) := by
  simp [bitsOf, List.getElem_map, List.getElem_reverse, List.getElem_range]

/-- One code is a prefix of another exactly when the longer one, shifted
right by the difference in lengths, equals the shorter one. -/
theorem bitsOf_prefix {c1 l1 c2 l2 : Nat} (h1 : c1 < 2 ^ l1) (h2 : c2 < 2 ^ l2)
    (h : bitsOf c1 l1 <+: bitsOf c2 l2) : l1 ≤ l2 ∧ c2 >>> (l2 - l1) = c1 := by
  have hle : l1 ≤ l2 := by
    have := h.length_le
    rwa [length_bitsOf, length_bitsOf] at this
  refine ⟨hle, Nat.eq_of_testBit_eq fun j => ?_⟩
  rw [Nat.testBit_shiftRight]
  by_cases hj : j < l1
  · have hi : l1 - 1 - j < (bitsOf c1 l1).length := by rw [length_bitsOf]; omega
    have hi2 : l1 - 1 - j < (bitsOf c2 l2).length := by rw [length_bitsOf]; omega
    have he := h.getElem hi
    rw [getElem_bitsOf, getElem_bitsOf] at he
    have e1 : l1 - 1 - (l1 - 1 - j) = j := by omega
    have e2 : l2 - 1 - (l1 - 1 - j) = l2 - l1 + j := by omega
    rw [e1, e2] at he
    exact he.symm
  · have a1 : c1 < 2 ^ j := Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
    have a2 : c2 < 2 ^ (l2 - l1 + j) :=
      Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow a1, Nat.testBit_lt_two_pow a2]

/-- The code is prefix-free, checked on the code values: no symbol's code,
shifted to the length of a shorter one, equals that shorter code. -/
def prefixFreeCheck : Bool :=
  (List.finRange 257).all fun a =>
    (List.finRange 257).all fun b =>
      a == b ||
        !((code a).2 ≤ (code b).2 && (code b).1 >>> ((code b).2 - (code a).2) == (code a).1)

theorem prefixFreeCheck_true : prefixFreeCheck = true := by decide +kernel

/-- The code is prefix-free: no symbol's code is a prefix of another's. This is
what makes "the bitwise concatenation of the codes" decodable (RFC 7541
Section 5.2, "using a Huffman code"). RFC 7541 Appendix B: "a canonical Huffman
code". -/
theorem prefix_free (a b : Sym) (h : symBits a <+: symBits b) : a = b := by
  have hc := prefixFreeCheck_true
  simp only [prefixFreeCheck, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not] at hc
  obtain ⟨hle, hsh⟩ := bitsOf_prefix (code_lt a) (code_lt b) h
  rcases hc a b with h1 | h1 | h1
  · exact h1
  · exact absurd hle h1
  · exact absurd hsh (by simpa using h1)

/-- The code is complete: the Kraft sum of the 257 codes is exactly 1
(measured in units of 2^-30). So every bit string is a sequence of whole codes
followed by an incomplete code, which is the reading Section 5.2 relies on
("an incomplete code at the end of the encoded data is to be considered as
padding"). -/
theorem kraft_complete :
    (codeTable.map (fun (_, l) => 2 ^ (30 - l))).sum = 2 ^ 30 := by decide +kernel

/-! ## Huffman decoding (RFC 7541 Section 5.2) -/

/- RFC 7541 §5.2, verbatim:

   Upon decoding, an incomplete code at the end of the encoded data is
   to be considered as padding and discarded.  A padding strictly longer
   than 7 bits MUST be treated as a decoding error.  A padding not
   corresponding to the most significant bits of the code for the EOS
   symbol MUST be treated as a decoding error.  A Huffman-encoded string
   literal containing the EOS symbol MUST be treated as a decoding
   error.
-/

/-- The Huffman decoding errors of RFC 7541 Section 5.2. -/
inductive HuffmanError where
  /-- "A Huffman-encoded string literal containing the EOS symbol MUST be
  treated as a decoding error." -/
  | eosSymbol
  /-- "A padding strictly longer than 7 bits MUST be treated as a decoding
  error." -/
  | paddingTooLong
  /-- "A padding not corresponding to the most significant bits of the code for
  the EOS symbol MUST be treated as a decoding error." -/
  | paddingNotEos
  deriving DecidableEq, Repr

/-- `p` is an incomplete code: a proper prefix of some symbol's code.
RFC 7541 Section 5.2: "an incomplete code at the end of the encoded data is to
be considered as padding and discarded". The empty string counts (no
padding). -/
def IncompleteCode (p : Bits) : Prop :=
  ∃ s : Sym, p <+: symBits s ∧ p.length < (symBits s).length

/- RFC 7541 §5.2, verbatim:

   Upon decoding, an incomplete code at the end of the encoded data is
   to be considered as padding and discarded.  A padding strictly longer
   than 7 bits MUST be treated as a decoding error.  A padding not
   corresponding to the most significant bits of the code for the EOS
   symbol MUST be treated as a decoding error.  A Huffman-encoded string
   literal containing the EOS symbol MUST be treated as a decoding
   error.
-/

/-- Padding that a decoder must accept: at most 7 bits, and equal to the most
significant bits of the EOS code. RFC 7541 Section 5.2. -/
def ValidPadding (p : Bits) : Prop :=
  p.length ≤ 7 ∧ p <+: symBits eos

/- RFC 7541 §5.2, verbatim:

   String literals that use Huffman encoding are encoded with the
   Huffman code defined in Appendix B (see examples for requests in
   Appendix C.4 and for responses in Appendix C.6).  The encoded data is
   the bitwise concatenation of the codes corresponding to each octet of
   the string literal.

   As the Huffman-encoded data doesn't always end at an octet boundary,
   some padding is inserted after it, up to the next octet boundary.  To
   prevent this padding from being misinterpreted as part of the string
   literal, the most significant bits of the code corresponding to the
   EOS (end-of-string) symbol are used.

   Upon decoding, an incomplete code at the end of the encoded data is
   to be considered as padding and discarded.  A padding strictly longer
   than 7 bits MUST be treated as a decoding error.  A padding not
   corresponding to the most significant bits of the code for the EOS
   symbol MUST be treated as a decoding error.  A Huffman-encoded string
   literal containing the EOS symbol MUST be treated as a decoding
   error.
-/

/-- The meaning of Huffman-encoded String Data: `data` decodes to the octet
string `s`. The bits of `data` are the codes of the octets of `s`, in order,
followed by valid padding. RFC 7541 Section 5.2 ("the bitwise concatenation of
the codes corresponding to each octet", "padding is inserted after it, up to the
next octet boundary", and the two padding rules). The octets of `s` are never
EOS (they are octets), so this also excludes EOS in the data. -/
def HuffmanDecodesTo (data s : List Byte) : Prop :=
  ∃ p, octetsBits data = huffBits s ++ p ∧ ValidPadding p

/-- When each Huffman decoding error applies to `data`. RFC 7541 Section 5.2.
The data is read as whole codes `ss` followed by an incomplete code `p` (the
padding). -/
def HuffmanErrorApplies (data : List Byte) : HuffmanError → Prop
  | .eosSymbol =>
      ∃ ss rest, octetsBits data = symsBits ss ++ symBits eos ++ rest
  | .paddingTooLong =>
      ∃ ss p, octetsBits data = symsBits ss ++ p ∧ IncompleteCode p ∧ 7 < p.length
  | .paddingNotEos =>
      ∃ ss p, octetsBits data = symsBits ss ++ p ∧ IncompleteCode p ∧
        ¬ p <+: symBits eos

/-- The contract for a Huffman decoder of String Data. It must accept exactly
the data that decodes to some octet string, return that string, and reject
everything else with an error that applies. RFC 7541 Section 5.2. -/
def HuffmanDecoderCorrect (dec : List Byte → Except HuffmanError (List Byte)) : Prop :=
  ∀ data,
    (∀ s, dec data = .ok s ↔ HuffmanDecodesTo data s) ∧
    (∀ e, dec data = .error e → HuffmanErrorApplies data e)

/-! ## Huffman encoding (RFC 7541 Section 5.2) -/

/-- The number of padding bits after `n` bits of codes: up to the next octet
boundary. RFC 7541 Section 5.2: "some padding is inserted after it, up to the
next octet boundary". -/
def padLen (n : Nat) : Nat := (8 - n % 8) % 8

/- RFC 7541 §5.2, verbatim:

   As the Huffman-encoded data doesn't always end at an octet boundary,
   some padding is inserted after it, up to the next octet boundary.  To
   prevent this padding from being misinterpreted as part of the string
   literal, the most significant bits of the code corresponding to the
   EOS (end-of-string) symbol are used.
-/

/-- What a Huffman encoder must produce for `s`: the codes of its octets, then
padding up to the next octet boundary made of "the most significant bits of
the code corresponding to the EOS (end-of-string) symbol". RFC 7541
Section 5.2. There is no choice: the output is fixed by `s`. -/
def HuffmanEncodes (s out : List Byte) : Prop :=
  octetsBits out = huffBits s ++ (symBits eos).take (padLen (huffBits s).length)

instance (s out : List Byte) : Decidable (HuffmanEncodes s out) :=
  inferInstanceAs (Decidable (_ = _))

/-- The contract for a Huffman encoder. RFC 7541 Section 5.2. -/
def HuffmanEncoderCorrect (enc : List Byte → List Byte) : Prop :=
  ∀ s, HuffmanEncodes s (enc s)

/-! ## Integers (RFC 7541 Section 5.1)

The integer representation is the prefix-int spec's (`PrefixIntProtoSpec`);
this section names it for the string literal's String Length and states the
string-literal decoder's contract on it. -/

/-- The value of the continuation octets of an integer, the first octet being
the least significant 7 bits. RFC 7541 Section 5.1: "reversing the order of the
octets in the list. Then, for each octet, its most significant bit is removed.
The remaining bits of the octets are concatenated". -/
abbrev contValue := PrefixInt.contValue

/-- The N-bit prefix of the first octet. RFC 7541 Section 5.1. The `8 - N` bits
above it belong to the representation that contains the integer (for a string
literal, the H flag). -/
def prefixOf (N : Nat) (first : Byte) : Nat := first.toNat % 2 ^ N

/-- A prefix size the RFC defines. RFC 7541 Section 5.1: "The prefix size, N,
is always between 1 and 8 bits." No other N gives an integer format. -/
abbrev PrefixSize (N : Nat) : Prop := PrefixInt.PrefixSize.Valid N

/- RFC 7541 §5.1, verbatim:

   Integers are used to represent name indexes, header field indexes, or
   string lengths.  An integer representation can start anywhere within
   an octet.  To allow for optimized processing, an integer
   representation always finishes at the end of an octet.

   An integer is represented in two parts: a prefix that fills the
   current octet and an optional list of octets that are used if the
   integer value does not fit within the prefix.  The number of bits of
   the prefix (called N) is a parameter of the integer representation.

   If the integer value is small enough, i.e., strictly less than 2^N-1,
   it is encoded within the N-bit prefix.

     0   1   2   3   4   5   6   7
   +---+---+---+---+---+---+---+---+
   | ? | ? | ? |       Value       |
   +---+---+---+-------------------+

    Figure 2: Integer Value Encoded within the Prefix (Shown for N = 5)

   Otherwise, all the bits of the prefix are set to 1, and the value,
   decreased by 2^N-1, is encoded using a list of one or more octets.
   The most significant bit of each octet is used as a continuation
   flag: its value is set to 1 except for the last octet in the list.
   The remaining bits of the octets are used to encode the decreased
   value.

     0   1   2   3   4   5   6   7
   +---+---+---+---+---+---+---+---+
   | ? | ? | ? | 1   1   1   1   1 |
   +---+---+---+-------------------+
   | 1 |    Value-(2^N-1) LSB      |
   +---+---------------------------+
                  ...
   +---+---------------------------+
   | 0 |    Value-(2^N-1) MSB      |
   +---+---------------------------+

    Figure 3: Integer Value Encoded after the Prefix (Shown for N = 5)

   Decoding the integer value from the list of octets starts by
   reversing the order of the octets in the list.  Then, for each octet,
   its most significant bit is removed.  The remaining bits of the
   octets are concatenated, and the resulting value is increased by
   2^N-1 to obtain the integer value.

   The prefix size, N, is always between 1 and 8 bits.  An integer
   starting at an octet boundary will have an 8-bit prefix.

   Pseudocode to represent an integer I is as follows:

   if I < 2^N - 1, encode I on N bits
   else
       encode (2^N - 1) on N bits
       I = I - (2^N - 1)
       while I >= 128
            encode (I % 128 + 128) on 8 bits
            I = I / 128
       encode I on 8 bits
   Pseudocode to decode an integer I is as follows:

   decode I from the next N bits
   if I < 2^N - 1, return I
   else
       M = 0
       repeat
           B = next octet
           I = I + (B & 127) * 2^M
           M = M + 7
       while B & 128 == 128
       return I

   Examples illustrating the encoding of integers are available in
   Appendix C.1.

   This integer representation allows for values of indefinite size.  It
   is also possible for an encoder to send a large number of zero
   values, which can waste octets and could be used to overflow integer
   values.  Integer encodings that exceed implementation limits -- in
   value or octet length -- MUST be treated as decoding errors.
   Different limits can be set for each of the different uses of
   integers, based on implementation constraints.
-/

/-- `first :: cont` represents the integer `v` with an N-bit prefix: the
prefix-int representation (`PrefixInt.Represents`, RFC 7541 Section 5.1,
Figures 2 and 3). N must be a prefix size the RFC defines (`PrefixSize`); for
any other N nothing is a representation. Redundant high-order zero groups (for
example `0x80 0x00`) are part of the format: the RFC notes "It is also
possible for an encoder to send a large number of zero values", and only
limits them through implementation limits. -/
def IntRep (N v : Nat) (first : Byte) (cont : List Byte) : Prop :=
  PrefixInt.RepresentsAt N (first :: cont) v

instance (N v : Nat) (first : Byte) (cont : List Byte) : Decidable (IntRep N v first cont) :=
  inferInstanceAs (Decidable (PrefixInt.RepresentsAt N (first :: cont) v))

/-- Implementation limits on an integer, chosen by the implementation: the
prefix-int limits (RFC 7541 Section 5.1: "Integer encodings that exceed
implementation limits -- in value or octet length -- MUST be treated as
decoding errors. Different limits can be set for each of the different uses of
integers"). `maxOctets` counts the prefix octet. -/
abbrev IntLimits := PrefixInt.Limits

/- RFC 7541 §5.1, verbatim:

   This integer representation allows for values of indefinite size.  It
   is also possible for an encoder to send a large number of zero
   values, which can waste octets and could be used to overflow integer
   values.  Integer encodings that exceed implementation limits -- in
   value or octet length -- MUST be treated as decoding errors.
   Different limits can be set for each of the different uses of
   integers, based on implementation constraints.
-/

/-- Integer decoding errors. -/
inductive IntError where
  /-- The input ends before the integer does (no octet, or no final octet with
  the most significant bit 0). RFC 7541 Section 5.1. -/
  | incomplete
  /-- The integer exceeds the implementation's limits, in value or in octet
  length. RFC 7541 Section 5.1, "MUST be treated as decoding errors". -/
  | exceedsLimit
  deriving DecidableEq, Repr

/-- `first :: cont` is the start of an integer representation, complete or
not: a prefix below 2^N - 1 with nothing after it, or a full prefix followed by
continuation octets of which all but possibly the last have the top bit set. -/
def IntStart (N : Nat) (first : Byte) (cont : List Byte) : Prop :=
  if prefixOf N first < 2 ^ N - 1 then cont = []
  else ∀ b ∈ cont.dropLast, 128 ≤ b.toNat

/-- The value read so far from `first :: cont`. Later octets only add to it, so
it is a lower bound on the final value. -/
def startValue (N : Nat) (first : Byte) (cont : List Byte) : Nat :=
  if prefixOf N first < 2 ^ N - 1 then prefixOf N first
  else 2 ^ N - 1 + contValue cont

/-- When each integer decoding error applies to the input `bytes`. RFC 7541
Section 5.1. -/
def IntErrorApplies (lim : IntLimits) (N : Nat) (bytes : List Byte) : IntError → Prop
  | .incomplete =>
      ¬ ∃ v first cont rest, bytes = first :: (cont ++ rest) ∧ IntRep N v first cont
  | .exceedsLimit =>
      ∃ first cont rest, bytes = first :: (cont ++ rest) ∧ IntStart N first cont ∧
        (lim.maxOctets < 1 + cont.length ∨ lim.maxValue < startValue N first cont)

/-- The contract for an integer decoder with prefix size N and limits `lim`. It
returns the value and the input after the integer. It must accept exactly the
inputs that start with a representation within the limits, and reject the rest
with an error that applies. N must be a prefix size the RFC defines
(`PrefixSize`), so no decoder meets this contract for any other N. RFC 7541
Section 5.1. -/
def IntDecoderCorrect (lim : IntLimits) (N : Nat)
    (dec : List Byte → Except IntError (Nat × List Byte)) : Prop :=
  PrefixSize N ∧
  ∀ bytes,
    (∀ v rest, dec bytes = .ok (v, rest) ↔
      ∃ first cont, bytes = first :: (cont ++ rest) ∧ IntRep N v first cont ∧
        PrefixInt.Within lim (first :: cont) v) ∧
    (∀ e, dec bytes = .error e → IntErrorApplies lim N bytes e)

/- RFC 7541 §5.1, verbatim:

   Integers are used to represent name indexes, header field indexes, or
   string lengths.  An integer representation can start anywhere within
   an octet.  To allow for optimized processing, an integer
   representation always finishes at the end of an octet.

   An integer is represented in two parts: a prefix that fills the
   current octet and an optional list of octets that are used if the
   integer value does not fit within the prefix.  The number of bits of
   the prefix (called N) is a parameter of the integer representation.

   If the integer value is small enough, i.e., strictly less than 2^N-1,
   it is encoded within the N-bit prefix.

     0   1   2   3   4   5   6   7
   +---+---+---+---+---+---+---+---+
   | ? | ? | ? |       Value       |
   +---+---+---+-------------------+

    Figure 2: Integer Value Encoded within the Prefix (Shown for N = 5)

   Otherwise, all the bits of the prefix are set to 1, and the value,
   decreased by 2^N-1, is encoded using a list of one or more octets.
   The most significant bit of each octet is used as a continuation
   flag: its value is set to 1 except for the last octet in the list.
   The remaining bits of the octets are used to encode the decreased
   value.

     0   1   2   3   4   5   6   7
   +---+---+---+---+---+---+---+---+
   | ? | ? | ? | 1   1   1   1   1 |
   +---+---+---+-------------------+
   | 1 |    Value-(2^N-1) LSB      |
   +---+---------------------------+
                  ...
   +---+---------------------------+
   | 0 |    Value-(2^N-1) MSB      |
   +---+---------------------------+

    Figure 3: Integer Value Encoded after the Prefix (Shown for N = 5)

   Decoding the integer value from the list of octets starts by
   reversing the order of the octets in the list.  Then, for each octet,
   its most significant bit is removed.  The remaining bits of the
   octets are concatenated, and the resulting value is increased by
   2^N-1 to obtain the integer value.

   The prefix size, N, is always between 1 and 8 bits.  An integer
   starting at an octet boundary will have an 8-bit prefix.

   Pseudocode to represent an integer I is as follows:

   if I < 2^N - 1, encode I on N bits
   else
       encode (2^N - 1) on N bits
       I = I - (2^N - 1)
       while I >= 128
            encode (I % 128 + 128) on 8 bits
            I = I / 128
       encode I on 8 bits
   Pseudocode to decode an integer I is as follows:

   decode I from the next N bits
   if I < 2^N - 1, return I
   else
       M = 0
       repeat
           B = next octet
           I = I + (B & 127) * 2^M
           M = M + 7
       while B & 128 == 128
       return I

   Examples illustrating the encoding of integers are available in
   Appendix C.1.

   This integer representation allows for values of indefinite size.  It
   is also possible for an encoder to send a large number of zero
   values, which can waste octets and could be used to overflow integer
   values.  Integer encodings that exceed implementation limits -- in
   value or octet length -- MUST be treated as decoding errors.
   Different limits can be set for each of the different uses of
   integers, based on implementation constraints.
-/

/-- What an integer encoder may produce for `v`, given the `8 - N` high bits
`high` of the first octet that belong to the enclosing representation: any
representation of `v` that keeps those high bits, as the prefix-int encoder
rule allows (`PrefixInt.EncoderMay`). RFC 7541 Section 5.1. -/
def IntEncodes (N v high : Nat) (out : List Byte) : Prop :=
  PrefixInt.EncoderMayAt N high v out

/-- The representation the pseudocode of RFC 7541 Section 5.1 produces: no
redundant zero groups (`PrefixInt.IsMinimal`). -/
def IntRepMinimal (N v : Nat) (first : Byte) (cont : List Byte) : Prop :=
  IntRep N v first cont ∧ PrefixInt.IsMinimal (first :: cont)

/-- The contract for an integer encoder. N must be a prefix size the RFC
defines (`PrefixSize`). RFC 7541 Section 5.1. -/
def IntEncoderCorrect (N : Nat) (enc : Nat → Nat → List Byte) : Prop :=
  PrefixSize N ∧ ∀ v high, high < 2 ^ (8 - N) → IntEncodes N v high (enc v high)

/-! ## String literals (RFC 7541 Section 5.2) -/

/-- The H flag: the most significant bit of the first octet. RFC 7541
Section 5.2, Figure 4: "H: A one-bit flag, H, indicating whether or not the
octets of the string are Huffman encoded." -/
def hFlag (first : Byte) : Bool := 128 ≤ first.toNat

/- RFC 7541 §5.2, verbatim:

   Header field names and header field values can be represented as
   string literals.  A string literal is encoded as a sequence of
   octets, either by directly encoding the string literal's octets or by
   using a Huffman code (see [HUFFMAN]).

     0   1   2   3   4   5   6   7
   +---+---+---+---+---+---+---+---+
   | H |    String Length (7+)     |
   +---+---------------------------+
   |  String Data (Length octets)  |
   +-------------------------------+

                  Figure 4: String Literal Representation

   A string literal representation contains the following fields:

   H: A one-bit flag, H, indicating whether or not the octets of the
      string are Huffman encoded.

   String Length:  The number of octets used to encode the string
      literal, encoded as an integer with a 7-bit prefix (see
      Section 5.1).

   String Data:  The encoded data of the string literal.  If H is '0',
      then the encoded data is the raw octets of the string literal.  If
      H is '1', then the encoded data is the Huffman encoding of the
      string literal.
-/

/-- `first :: cont ++ data` is a string literal whose decoded value is `v`.
RFC 7541 Section 5.2: String Length is "The number of octets used to encode
the string literal, encoded as an integer with a 7-bit prefix"; the String Data
is that many octets; "If H is '0', then the encoded data is the raw octets of
the string literal. If H is '1', then the encoded data is the Huffman encoding
of the string literal." -/
def StringRep (v : List Byte) (first : Byte) (cont data : List Byte) : Prop :=
  IntRep 7 data.length first cont ∧
  (if hFlag first then HuffmanDecodesTo data v else data = v)

/- RFC 7541 §7.4, verbatim:

   An implementation has to set a limit for the values it accepts for
   integers, as well as for the encoded length (see Section 5.1).  In
   the same way, it has to set a limit to the length it accepts for
   string literals (see Section 5.2).
-/

/-- String literal decoding errors. -/
inductive StringError where
  /-- The String Length field is incomplete or over the limits. RFC 7541
  Sections 5.1 and 5.2. -/
  | length (e : IntError)
  /-- Fewer than String Length octets follow. RFC 7541 Section 5.2, Figure 4:
  "String Data (Length octets)". -/
  | incomplete
  /-- The Huffman-encoded data is invalid. RFC 7541 Section 5.2. -/
  | huffman (e : HuffmanError)
  deriving DecidableEq, Repr

/-- When each string literal decoding error applies to the input `bytes`,
with limits `lim` on the String Length integer. RFC 7541 Sections 5.1 and
5.2. -/
def StringErrorApplies (lim : IntLimits) (bytes : List Byte) : StringError → Prop
  | .length e => IntErrorApplies lim 7 bytes e
  | .incomplete =>
      ∃ n first cont rest, bytes = first :: (cont ++ rest) ∧ IntRep 7 n first cont ∧
        PrefixInt.Within lim (first :: cont) n ∧ rest.length < n
  | .huffman e =>
      ∃ first cont data rest, bytes = first :: (cont ++ data ++ rest) ∧
        IntRep 7 data.length first cont ∧ PrefixInt.Within lim (first :: cont) data.length ∧
        hFlag first = true ∧ HuffmanErrorApplies data e

/-- The contract for a string literal decoder with limits `lim` on String
Length. It returns the decoded octets and the input after the literal. It must
accept exactly the inputs that start with a valid string literal within the
limits, and reject the rest with an error that applies. RFC 7541 Section 5.2. -/
def StringDecoderCorrect (lim : IntLimits)
    (dec : List Byte → Except StringError (List Byte × List Byte)) : Prop :=
  ∀ bytes,
    (∀ v rest, dec bytes = .ok (v, rest) ↔
      ∃ first cont data, bytes = first :: (cont ++ data ++ rest) ∧
        StringRep v first cont data ∧ PrefixInt.Within lim (first :: cont) data.length) ∧
    (∀ e, dec bytes = .error e → StringErrorApplies lim bytes e)

/-- What a string literal encoder may produce for `v`: a string literal whose
value is `v`, raw or Huffman-encoded (the RFC leaves the choice to the
encoder). With H = 1 the data is fixed: see `huffmanDecodesTo_iff_encodes`.
RFC 7541 Section 5.2. -/
def StringEncodes (v out : List Byte) : Prop :=
  ∃ first cont data, out = first :: (cont ++ data) ∧ StringRep v first cont data

/-- The contract for a string literal encoder; `huff` is the encoder's choice
of the H flag. RFC 7541 Section 5.2. -/
def StringEncoderCorrect (enc : Bool → List Byte → List Byte) : Prop :=
  ∀ huff v, StringEncodes v (enc huff v) ∧
    ∃ first rest, enc huff v = first :: rest ∧ hFlag first = huff

/-! ## Reference functions

Executable versions of the rules above, with one fixed order of errors. They
are used to check the spec against the RFC's examples; implementations are
judged against the contracts, not against these. -/

/-- The symbol whose code is exactly `acc`, if any. -/
def matchCode (acc : Bits) : Option Sym :=
  (List.finRange 257).find? (fun s => code s == (bitsVal acc, acc.length))

/-- Read a bit string as whole codes, returning the symbols and the
incomplete code left at the end. -/
def segment (bits : Bits) : List Sym × Bits :=
  go [] bits []
where
  go (acc : Bits) : Bits → List Sym → List Sym × Bits
    | [], out => (out.reverse, acc)
    | b :: bs, out =>
        match matchCode (acc ++ [b]) with
        | some s => go [] bs (s :: out)
        | none => go (acc ++ [b]) bs out

/-- Reference Huffman decoder. -/
def decodeHuffman (data : List Byte) : Except HuffmanError (List Byte) :=
  let (ss, pad) := segment (octetsBits data)
  if ss.contains eos then .error .eosSymbol
  else if 7 < pad.length then .error .paddingTooLong
  else if !pad.isPrefixOf (symBits eos) then .error .paddingNotEos
  else .ok (ss.map (fun s => UInt8.ofNat s.val))

/-- Reference Huffman encoder. -/
def encodeHuffman (s : List Byte) : List Byte :=
  bitsToOctets (huffBits s ++ (symBits eos).take (padLen (huffBits s).length))

/-- The integer errors of what the continuation reader reports: input that ends
first is `incomplete`, a value or octet count past a limit is
`exceedsLimit`. -/
def ofContRead : PrefixInt.ContRead → Except IntError (Nat × List Byte)
  | .value v rest => .ok (v, rest)
  | .needMore => .error .incomplete
  | .decodingError => .error .exceedsLimit

/-- Reference integer decoder, following the pseudocode of RFC 7541
Section 5.1. The continuation octets are read by the prefix-int reference
reader (`PrefixInt.readCont`), counting the prefix octet. -/
def decodeInt (lim : IntLimits) (N : Nat) (bytes : List Byte) :
    Except IntError (Nat × List Byte) :=
  match bytes with
  | [] => .error .incomplete
  | first :: rest =>
      let p := prefixOf N first
      if p < 2 ^ N - 1 then
        if lim.maxValue < p || lim.maxOctets < 1 then .error .exceedsLimit
        else .ok (p, rest)
      else ofContRead (PrefixInt.readCont lim p 0 1 rest)

/-- Reference integer encoder, the pseudocode of RFC 7541 Section 5.1, with the
continuation octets written by the prefix-int encoder (`PrefixInt.contEncode`). -/
def encodeInt (N v high : Nat) : List Byte :=
  if v < 2 ^ N - 1 then [UInt8.ofNat (high * 2 ^ N + v)]
  else UInt8.ofNat (high * 2 ^ N + (2 ^ N - 1)) :: PrefixInt.contEncode (v - (2 ^ N - 1))

/-- Reference string literal decoder. -/
def decodeString (lim : IntLimits) (bytes : List Byte) :
    Except StringError (List Byte × List Byte) :=
  match bytes with
  | [] => .error (.length .incomplete)
  | first :: _ =>
      match decodeInt lim 7 bytes with
      | .error e => .error (.length e)
      | .ok (n, rest) =>
          if rest.length < n then .error .incomplete
          else
            let data := rest.take n
            if hFlag first then
              match decodeHuffman data with
              | .ok v => .ok (v, rest.drop n)
              | .error e => .error (.huffman e)
            else .ok (data, rest.drop n)

/-- Reference string literal encoder. -/
def encodeString (huff : Bool) (v : List Byte) : List Byte :=
  if huff then
    let d := encodeHuffman v
    encodeInt 7 d.length 1 ++ d
  else encodeInt 7 v.length 0 ++ v

/-! ## Agreement of the encoder and decoder rules

With H = 1, the padding rules of Section 5.2 leave the encoder no choice: the
data that decodes to `s` is exactly the data a Huffman encoder must produce for
`s`. -/

theorem length_octetsBits (bs : List Byte) : (octetsBits bs).length = 8 * bs.length := by
  induction bs with
  | nil => simp [octetsBits]
  | cons b bs ih =>
      simp only [octetsBits, List.flatMap_cons, List.length_append] at ih ⊢
      rw [ih, byteBits, length_bitsOf, List.length_cons]
      omega

theorem huffmanDecodesTo_iff_encodes (data s : List Byte) :
    HuffmanDecodesTo data s ↔ HuffmanEncodes s data := by
  have heos : (symBits eos).length = 30 := by decide +kernel
  constructor
  · rintro ⟨p, hbits, hlen, hpre⟩
    have hl := congrArg List.length hbits
    rw [length_octetsBits, List.length_append] at hl
    have hp : p.length = padLen (huffBits s).length := by
      unfold padLen; omega
    rw [List.prefix_iff_eq_take, hp] at hpre
    unfold HuffmanEncodes
    rw [hbits, ← hpre]
  · intro h
    refine ⟨_, h, ?_, List.take_prefix _ _⟩
    rw [List.length_take, heos]
    unfold padLen
    omega

/-! ### The reference encoder, over octets

`HuffmanEncodes` and `HuffmanDecodesTo` are stated on bit strings. The
reference encoder writes octets. On every octet string they agree: data
decodes to `s` exactly when it is the reference encoder's output for `s`. A
spec that accepts Huffman data by re-encoding (QPACK) therefore accepts
exactly the data Section 5.2 allows, valid EOS-prefix padding included. -/

/-- Every symbol's code is at least five bits long (Appendix B). -/
theorem code_length_ge (s : Sym) : 5 ≤ (code s).2 := by
  have h : (List.finRange 257).all (fun s => decide (5 ≤ (code s).2)) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at h
  exact h s

theorem byteBits_eq (b : Byte) : byteBits b =
    [b.toNat.testBit 7, b.toNat.testBit 6, b.toNat.testBit 5, b.toNat.testBit 4,
      b.toNat.testBit 3, b.toNat.testBit 2, b.toNat.testBit 1, b.toNat.testBit 0] := rfl

/-- Eight bits read back as the octet they make. -/
theorem byteBits_bitsVal : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
    byteBits (UInt8.ofNat (bitsVal [b0, b1, b2, b3, b4, b5, b6, b7])) =
      [b0, b1, b2, b3, b4, b5, b6, b7] := by
  decide +kernel

/-- An octet's eight bits make the octet again. -/
theorem bitsVal_byteBits (b : Byte) : UInt8.ofNat (bitsVal (byteBits b)) = b := by
  have h : (List.range 256).all
      (fun n => (UInt8.ofNat (bitsVal (byteBits (UInt8.ofNat n)))).toNat == n) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  have hb := h b.toNat b.toNat_lt
  rw [UInt8.ofNat_toNat] at hb
  exact UInt8.toNat_inj.mp hb

/-- Whole octets of bits, cut into octets, give the same bits back. -/
theorem octetsBits_bitsToOctets : ∀ bits : Bits, bits.length % 8 = 0 →
    octetsBits (bitsToOctets bits) = bits
  | [], _ => rfl
  | [_], h => by simp at h
  | [_, _], h => by simp at h
  | [_, _, _], h => by simp at h
  | [_, _, _, _], h => by simp at h
  | [_, _, _, _, _], h => by simp at h
  | [_, _, _, _, _, _], h => by simp at h
  | [_, _, _, _, _, _, _], h => by simp at h
  | a :: b :: c :: d :: e :: f :: g :: h :: rest, hl => by
    have hrest : rest.length % 8 = 0 := by
      simp only [List.length_cons] at hl
      omega
    simp only [bitsToOctets, octetsBits, List.flatMap_cons]
    rw [byteBits_bitsVal]
    change [a, b, c, d, e, f, g, h] ++ octetsBits (bitsToOctets rest) =
      a :: b :: c :: d :: e :: f :: g :: h :: rest
    rw [octetsBits_bitsToOctets rest hrest]
    rfl

/-- The bits of octets, cut into octets, give the same octets back. -/
theorem bitsToOctets_octetsBits : ∀ data : List Byte, bitsToOctets (octetsBits data) = data
  | [] => rfl
  | b :: data => by
    have e : octetsBits (b :: data) = byteBits b ++ octetsBits data := by
      simp [octetsBits]
    rw [e, byteBits_eq]
    simp only [List.cons_append, List.nil_append, bitsToOctets]
    rw [← byteBits_eq, bitsVal_byteBits, bitsToOctets_octetsBits data]

/-- The reference encoder writes the one encoding Section 5.2 allows. -/
theorem encodeHuffman_encodes (s : List Byte) : HuffmanEncodes s (encodeHuffman s) := by
  have heos : (symBits eos).length = 30 := by decide +kernel
  unfold HuffmanEncodes encodeHuffman
  apply octetsBits_bitsToOctets
  have hpad : padLen (huffBits s).length < 8 := by unfold padLen; omega
  rw [List.length_append, List.length_take, heos, Nat.min_eq_left (by omega)]
  unfold padLen
  omega

/-- Section 5.2 allows exactly the reference encoder's output. -/
theorem encodes_iff_encodeHuffman (s data : List Byte) :
    HuffmanEncodes s data ↔ encodeHuffman s = data := by
  constructor
  · intro h
    unfold encodeHuffman
    unfold HuffmanEncodes at h
    rw [← h, bitsToOctets_octetsBits]
  · rintro rfl
    exact encodeHuffman_encodes s

/-- Huffman-encoded data decodes to `s` exactly when it is the reference
encoder's output for `s` (RFC 7541 Section 5.2). -/
theorem huffmanDecodesTo_iff_encodeHuffman (data s : List Byte) :
    HuffmanDecodesTo data s ↔ encodeHuffman s = data :=
  (huffmanDecodesTo_iff_encodes data s).trans (encodes_iff_encodeHuffman s data)

/-! ## The reference decoder

`huffmanDecode` reads codes greedily and accepts the candidate only if the
reference encoder writes exactly the data back. Because the code is
prefix-free and no octet's code is a prefix of valid padding, the greedy
reading finds the decoded string whenever there is one, so the decoder
accepts exactly the data `HuffmanDecodesTo` allows (RFC 7541 Section 5.2,
`huffmanDecode_iff`). HPACK and QPACK decode string literals with it. -/

/-- The code of one octet (symbols 0..255; EOS is never an octet's code). -/
def octetBits (b : Byte) : Bits := symBits (octetSym b)

/-- One step of reading codes: the octet whose code starts `bits`. -/
def matchOctet (bits : Bits) : Option (Byte × Bits) :=
  (List.range 256).findSome? fun s =>
    match codeTable[s]? with
    | some (c, l) =>
      let cb := bitsOf c l
      if cb.isPrefixOf bits then some (s.toUInt8, bits.drop l) else none
    | none => none

/-- Reads codes from the front of `bits` for as long as one matches. -/
def readOctets : Nat → Bits → List Byte
  | 0, _ => []
  | f + 1, bits =>
    match matchOctet bits with
    | some (b, rest) => b :: readOctets f rest
    | none => []

/-- Huffman decoding. The candidate is read code by code; it is accepted only
if its encoding is exactly `d`. -/
def huffmanDecode (d : List Byte) : Option (List Byte) :=
  let bits := octetsBits d
  let s := readOctets bits.length bits
  if encodeHuffman s = d then some s else none

theorem huffmanDecode_sound (d s : List Byte) (h : huffmanDecode d = some s) :
    encodeHuffman s = d := by
  unfold huffmanDecode at h
  simp only at h
  split at h
  · rename_i hc
    cases h
    exact hc
  · cases h

section Decoder

/-- What `matchOctet` tries for one symbol number. -/
private def tryCode (bits : Bits) (s : Nat) : Option (Byte × Bits) :=
  match codeTable[s]? with
  | some (c, l) =>
    let cb := bitsOf c l
    if cb.isPrefixOf bits then some (s.toUInt8, bits.drop l) else none
  | none => none

private theorem matchOctet_tryCode (bits : Bits) :
    matchOctet bits = (List.range 256).findSome? (tryCode bits) := rfl

private theorem codeTable_get (s : Nat) (h : s < 256) :
    codeTable[s]? = some ((code ⟨s, by omega⟩).1, (code ⟨s, by omega⟩).2) := by
  have hl : s < codeTable.length := by
    rw [codeTable_length]
    omega
  simp only [code, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]

private theorem tryCode_lt (bits : Bits) (s : Nat) (h : s < 256) :
    tryCode bits s =
      if (symBits ⟨s, by omega⟩).isPrefixOf bits then
        some (s.toUInt8, bits.drop (symBits ⟨s, by omega⟩).length)
      else none := by
  unfold tryCode
  rw [codeTable_get s h, symBits, length_bitsOf]

private theorem octetSym_toUInt8 (s : Nat) (h : s < 256) :
    octetSym s.toUInt8 = ⟨s, by omega⟩ := by
  apply Fin.ext
  simp only [octetSym]
  exact UInt8.toNat_ofNat_of_lt' h

private theorem octetSym_injective {a b : Byte} (h : octetSym a = octetSym b) : a = b := by
  have := congrArg Fin.val h
  exact UInt8.toNat_inj.mp this

/-- What `matchOctet` reports is one octet's code and the bits after it. -/
private theorem matchOctet_some {bits rest : Bits} {b : Byte}
    (h : matchOctet bits = some (b, rest)) : octetBits b ++ rest = bits := by
  rw [matchOctet_tryCode] at h
  obtain ⟨s, hs, hf⟩ := List.exists_of_findSome?_eq_some h
  have hs' := List.mem_range.mp hs
  rw [tryCode_lt bits s hs'] at hf
  split at hf
  · rename_i hp
    simp only [Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    have hpre := List.prefix_iff_eq_append.mp (List.isPrefixOf_iff_prefix.mp hp)
    simp only [octetBits, octetSym_toUInt8 s hs']
    exact hpre
  · cases hf

/-- `matchOctet` reports nothing exactly when no octet's code starts the
bits. -/
private theorem matchOctet_none (bits : Bits) :
    matchOctet bits = none ↔ ∀ b : Byte, ¬ octetBits b <+: bits := by
  rw [matchOctet_tryCode, List.findSome?_eq_none_iff]
  constructor
  · intro h b hb
    have hf := h b.toNat (List.mem_range.mpr b.toNat_lt)
    rw [tryCode_lt bits b.toNat b.toNat_lt] at hf
    have hp : (symBits ⟨b.toNat, by have := b.toNat_lt; omega⟩).isPrefixOf bits = true :=
      List.isPrefixOf_iff_prefix.mpr hb
    rw [ite_eq_left hp] at hf
    cases hf
  · intro h s hs
    have hs' := List.mem_range.mp hs
    rw [tryCode_lt bits s hs']
    apply ite_eq_right
    intro hp
    apply h s.toUInt8
    simp only [octetBits, octetSym_toUInt8 s hs']
    exact List.isPrefixOf_iff_prefix.mp hp

/-- An octet's code followed by any bits reads as that octet. -/
theorem matchOctet_code (b : Byte) (rest : Bits) :
    matchOctet (octetBits b ++ rest) = some (b, rest) := by
  cases h : matchOctet (octetBits b ++ rest) with
  | none => exact absurd (List.prefix_append _ _) ((matchOctet_none _).mp h b)
  | some found =>
    obtain ⟨b', rest'⟩ := found
    have he := matchOctet_some h
    have hsym : octetSym b' = octetSym b := by
      rcases List.prefix_or_prefix_of_prefix (List.prefix_append (octetBits b') rest')
          (he ▸ List.prefix_append (octetBits b) rest) with hp | hp
      · exact prefix_free _ _ hp
      · exact (prefix_free _ _ hp).symm
    have hb := octetSym_injective hsym
    subst hb
    rw [List.append_cancel_left he]

/-- Valid padding starts with no octet's code. -/
theorem matchOctet_padding {p : Bits} (hp : ValidPadding p) : matchOctet p = none := by
  rw [matchOctet_none]
  intro b hb
  have he := prefix_free _ _ (hb.trans hp.2)
  have := congrArg Fin.val he
  have hb' := b.toNat_lt
  simp only [octetSym, eos] at this
  omega

private theorem huffBits_cons (b : Byte) (t : List Byte) :
    huffBits (b :: t) = octetBits b ++ huffBits t := by
  simp [huffBits, symsBits, octetBits]

private theorem length_le_huffBits : ∀ s : List Byte, s.length ≤ (huffBits s).length
  | [] => by simp [huffBits, symsBits]
  | b :: t => by
    rw [huffBits_cons, List.length_append, List.length_cons]
    have := length_le_huffBits t
    have hc := code_length_ge (octetSym b)
    simp only [octetBits, symBits, length_bitsOf]
    omega

/-- The codes of an octet string followed by valid padding read back as the
string. -/
theorem readOctets_huffBits : ∀ (s : List Byte) (p : Bits) (fuel : Nat), ValidPadding p →
    s.length ≤ fuel → readOctets fuel (huffBits s ++ p) = s
  | [], _, 0, _, _ => rfl
  | [], p, _ + 1, hp, _ => by
    simp only [huffBits, symsBits, List.map_nil, List.flatMap_nil, List.nil_append, readOctets,
      matchOctet_padding hp]
  | _ :: _, _, 0, _, h => absurd h (by simp)
  | b :: t, p, fuel + 1, hp, h => by
    rw [huffBits_cons, List.append_assoc]
    simp only [readOctets, matchOctet_code]
    rw [readOctets_huffBits t p fuel hp (by simp only [List.length_cons] at h; omega)]

/-- RFC 7541 Section 5.2: the reference decoder accepts exactly the data the
relation allows, and returns its decoded octets. -/
theorem huffmanDecode_iff (d s : List Byte) : huffmanDecode d = some s ↔ HuffmanDecodesTo d s := by
  constructor
  · intro h
    exact (huffmanDecodesTo_iff_encodeHuffman d s).mpr (huffmanDecode_sound d s h)
  · intro h
    have henc : encodeHuffman s = d := (huffmanDecodesTo_iff_encodeHuffman d s).mp h
    obtain ⟨p, hbits, hp⟩ := h
    have fuel : s.length ≤ (huffBits s ++ p).length := by
      rw [List.length_append]
      have := length_le_huffBits s
      omega
    unfold huffmanDecode
    dsimp only
    rw [hbits, readOctets_huffBits s p _ hp fuel, ite_eq_left henc]

/-- Data decodes to at most one octet string. -/
theorem huffmanDecodesTo_unique {d s t : List Byte} (hs : HuffmanDecodesTo d s)
    (ht : HuffmanDecodesTo d t) : s = t := by
  have a := (huffmanDecode_iff d s).mpr hs
  have b := (huffmanDecode_iff d t).mpr ht
  rw [a] at b
  exact Option.some.inj b

end Decoder

/-! ## The RFC's examples

RFC 7541 Appendix C.1 (integers), C.4.1 to C.4.3 and C.6.1 (Huffman-encoded
string literals). -/

/-- Octets from a string, one octet per character (the examples are ASCII). -/
def ascii (s : String) : List Byte := s.toList.map (fun c => UInt8.ofNat c.toNat)

/-- Appendix C.1.1: 10 with a 5-bit prefix is the single octet `01010`. -/
example : IntRep 5 10 0x0a [] := by decide +kernel
example : decodeInt ⟨1000, 4⟩ 5 [0x0a] = .ok (10, []) := by decide +kernel
example : encodeInt 5 10 0 = [0x0a] := by decide +kernel

/-- Appendix C.1.2: 1337 with a 5-bit prefix is `11111 10011010 00001010`. -/
example : IntRep 5 1337 0x1f [0x9a, 0x0a] := by decide +kernel
example : decodeInt ⟨2000, 4⟩ 5 [0x1f, 0x9a, 0x0a] = .ok (1337, []) := by decide +kernel
example : encodeInt 5 1337 0 = [0x1f, 0x9a, 0x0a] := by decide +kernel
/-- The same integer over the limits is rejected. -/
example : decodeInt ⟨1000, 4⟩ 5 [0x1f, 0x9a, 0x0a] = .error .exceedsLimit := by decide +kernel
example : decodeInt ⟨2000, 2⟩ 5 [0x1f, 0x9a, 0x0a] = .error .exceedsLimit := by decide +kernel
example : decodeInt ⟨2000, 4⟩ 5 [0x1f, 0x9a] = .error .incomplete := by decide +kernel

/-- Appendix C.1.3: 42 starting at an octet boundary (8-bit prefix). -/
example : IntRep 8 42 0x2a [] := by decide +kernel
example : decodeInt ⟨1000, 4⟩ 8 [0x2a] = .ok (42, []) := by decide +kernel

/-- Appendix C.4.1: "www.example.com". -/
example : HuffmanEncodes (ascii "www.example.com")
    [0xf1, 0xe3, 0xc2, 0xe5, 0xf2, 0x3a, 0x6b, 0xa0, 0xab, 0x90, 0xf4, 0xff] := by
  decide +kernel
example : decodeHuffman
    [0xf1, 0xe3, 0xc2, 0xe5, 0xf2, 0x3a, 0x6b, 0xa0, 0xab, 0x90, 0xf4, 0xff] =
    .ok (ascii "www.example.com") := by decide +kernel
/-- The whole string literal of C.4.1: `8c` is H = 1, String Length 12. -/
example : decodeString ⟨4096, 4⟩
    [0x8c, 0xf1, 0xe3, 0xc2, 0xe5, 0xf2, 0x3a, 0x6b, 0xa0, 0xab, 0x90, 0xf4, 0xff] =
    .ok (ascii "www.example.com", []) := by decide +kernel
example : encodeString true (ascii "www.example.com") =
    [0x8c, 0xf1, 0xe3, 0xc2, 0xe5, 0xf2, 0x3a, 0x6b, 0xa0, 0xab, 0x90, 0xf4, 0xff] := by
  decide +kernel

/-- Appendix C.4.2: "no-cache". -/
example : HuffmanEncodes (ascii "no-cache") [0xa8, 0xeb, 0x10, 0x64, 0x9c, 0xbf] := by
  decide +kernel

/-- Appendix C.4.3: "custom-key" and "custom-value". -/
example : HuffmanEncodes (ascii "custom-key")
    [0x25, 0xa8, 0x49, 0xe9, 0x5b, 0xa9, 0x7d, 0x7f] := by decide +kernel
example : HuffmanEncodes (ascii "custom-value")
    [0x25, 0xa8, 0x49, 0xe9, 0x5b, 0xb8, 0xe8, 0xb4, 0xbf] := by decide +kernel

/-- Appendix C.6.1: "302", "private", the date and the location. -/
example : HuffmanEncodes (ascii "302") [0x64, 0x02] := by decide +kernel
example : HuffmanEncodes (ascii "private") [0xae, 0xc3, 0x77, 0x1a, 0x4b] := by decide +kernel
example : HuffmanEncodes (ascii "Mon, 21 Oct 2013 20:13:21 GMT")
    [0xd0, 0x7a, 0xbe, 0x94, 0x10, 0x54, 0xd4, 0x44, 0xa8, 0x20, 0x05, 0x95,
     0x04, 0x0b, 0x81, 0x66, 0xe0, 0x82, 0xa6, 0x2d, 0x1b, 0xff] := by decide +kernel
example : HuffmanEncodes (ascii "https://www.example.com")
    [0x9d, 0x29, 0xad, 0x17, 0x18, 0x63, 0xc7, 0x8f, 0x0b, 0x97, 0xc8, 0xe9,
     0xae, 0x82, 0xae, 0x43, 0xd3] := by decide +kernel

/-- The three Section 5.2 errors on small inputs. `0xff 0xff 0xff 0xff` is 32 one
bits: EOS (30 ones) followed by 2 bits. -/
example : decodeHuffman [0xff, 0xff, 0xff, 0xff] = .error .eosSymbol := by decide +kernel
/-- `0xff` alone is 8 one bits of an incomplete code: padding longer than 7. -/
example : decodeHuffman [0xff] = .error .paddingTooLong := by decide +kernel
/-- `0x00` is the 5-bit code of '0' followed by `000`, which is not a prefix of
EOS. -/
example : decodeHuffman [0x00] = .error .paddingNotEos := by decide +kernel
/-- `0x07` is `00000 111`: '0' followed by 3 bits of EOS padding. -/
example : decodeHuffman [0x07] = .ok (ascii "0") := by decide +kernel

/-- Prefix sizes outside 1 to 8 give no representation. -/
example : ¬ IntRep 0 0 0x00 [] := by decide +kernel
example : ¬ IntRep 9 1 0x01 [] := by decide +kernel

/-! ## Remaining Huffman strings in Appendix C.6

The first response's literals and all request literals are checked above.
The second and third responses add these four distinct values.
-/

/-- Appendix C.6.2: the redirect status. -/
example : HuffmanEncodes (ascii "307") [0x64, 0x0e, 0xff] := by decide +kernel
example : decodeHuffman [0x64, 0x0e, 0xff] = .ok (ascii "307") := by decide +kernel

/-- Appendix C.6.3: the updated date. -/
example : HuffmanEncodes (ascii "Mon, 21 Oct 2013 20:13:22 GMT")
    [0xd0, 0x7a, 0xbe, 0x94, 0x10, 0x54, 0xd4, 0x44, 0xa8, 0x20, 0x05,
      0x95, 0x04, 0x0b, 0x81, 0x66, 0xe0, 0x84, 0xa6, 0x2d, 0x1b, 0xff] := by decide +kernel

/-- Appendix C.6.3: the content coding. -/
example : HuffmanEncodes (ascii "gzip") [0x9b, 0xd9, 0xab] := by decide +kernel
example : decodeString ⟨4096, 4⟩ [0x83, 0x9b, 0xd9, 0xab] =
    .ok (ascii "gzip", []) := by decide +kernel

/-- Appendix C.6.3: the full cookie value, including its EOS-prefix padding. -/
example : HuffmanEncodes
    (ascii "foo=ASDJKHQKBZXOQWEOPIUAXQWEOIU; max-age=3600; version=1")
    [0x94, 0xe7, 0x82, 0x1d, 0xd7, 0xf2, 0xe6, 0xc7, 0xb3, 0x35, 0xdf, 0xdf,
      0xcd, 0x5b, 0x39, 0x60, 0xd5, 0xaf, 0x27, 0x08, 0x7f, 0x36, 0x72, 0xc1,
      0xab, 0x27, 0x0f, 0xb5, 0x29, 0x1f, 0x95, 0x87, 0x31, 0x60, 0x65, 0xc0,
      0x03, 0xed, 0x4e, 0xe5, 0xb1, 0x06, 0x3d, 0x50, 0x07] := by decide +kernel

/-- Section 5.2: a declared string length cannot consume missing octets. -/
example : decodeString ⟨4096, 4⟩ [0x83, 0x9b, 0xd9] =
    .error .incomplete := by decide +kernel

end Fictionet.Spec.Huffman
