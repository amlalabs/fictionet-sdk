import Charsets.Table
import Charsets.Repertoire
import Charsets.Normalize
import Charsets.Hangul
import Charsets.NormalizeTest
import Charsets.Prep
import Charsets.PrepFacts
import Charsets.PrepAscii
import Charsets.Iso2022

/-!
# Character data for the protocol specifications

One home for the character tables the ASN.1, X.509 and private key
specifications share, with the theorems they rely on. The tables under
`Charsets/Data` are generated from the published data files by `Gen.lean`;
each names its sources and their SHA-256.

| Source | Rule | Stated by |
| --- | --- | --- |
| X.680 41.2, Table 9 | NumericString characters | `IsNumeric` |
| X.680 41.4, Table 10 | PrintableString characters | `IsPrintable` |
| X.680 41, Table 8 | IA5String, VisibleString characters | `IsIa5`, `IsVisible` |
| X.680 41.6, 41.7; ISO/IEC 10646:2003 7 b) | only allocated or private use positions | `IsUcs`, `isUcs_iff`, `IsUcs.scalar` |
| X.680 41.15 | BMPString holds the Basic Multilingual Plane | `IsBmp` |
| RFC 4518 2.2 | Map | `map`, `map_tables_disjoint` |
| RFC 4518 2.3; UAX #15 R2 | Normalization Form KC | `nfkc`, `tablePair_iff`, `decompose_complete`, `nfkc_conforms`, `nfkc_hangul` |
| RFC 4518 2.4 | Prohibit | `IsProhibited`, `prohibited_iff`, `unassigned_iff` |
| RFC 4518 2.5 | Check bidi: nothing is done | `prepare` |
| RFC 4518 2.6.1 to 2.6.3 | Insignificant Character Handling | `insignificant` |
| RFC 4518 2 | failure makes the assertion Undefined | `prepare`, `prepare_eq_none_iff`, `evaluate`, `evaluate_undefined_iff` |
| RFC 5280 7.1 | caseIgnoreMatch after preparation | `Profile.caseIgnore`, `Match`, `match_equivalence` |
| ISO/IEC 2375 Annex A.1; ISO-IR 1, 6, 87, 102, 103, 106, 107, 126, 144, 150, 153, 156, 164, 165, 168 | register entries: kind, escape sequences, cells | `Iso2022.Entry`, `Iso2022.held`, `Iso2022.Register.Extends` |
| X.680 41 Table 8; X.690 8.23.5.2 Table 3 | TeletexString, VideotexString, GraphicString, GeneralString | `Iso2022.teletex`, `Iso2022.videotex`, `Iso2022.graphic`, `Iso2022.general` |
| X.690 8.23.5; ISO/IEC 2022 7.3, 8.3 to 8.5, 14 | reading the octets: designations, shifts, control sets | `Iso2022.read`, `Iso2022.Ber` |
| ISO-IR 103, T.61 4.1.3.1 and Annex B; ISO-IR 156, ISO/IEC 6937 8.3 | combining characters | `Iso2022.combining` |
| ISO/IEC 6429 5.4; T.61 4.2.3.1 c) | control sequences | `Iso2022.csiSyntax`, `Iso2022.teletexCsiSyntax` |
| X.690 11.4, 7.4 | the one DER coding | `Iso2022.derCoding`, `Iso2022.Der`, `Iso2022.read_derCoding`, `Iso2022.held_sound`, `Iso2022.teletex_der_reads` |
| X.690 8.23.5, 11.4 | whether octets are contents is decidable | `Iso2022.IsBer`, `Iso2022.IsDer`, `Iso2022.isBer_iff`, `Iso2022.isDer_iff` |

Preparation is not idempotent in general (`prepare_twice_differs`). It is on
ISO 646 strings (`prepare_ascii_idempotent`).

Inputs these must reject or tell apart, and the examples of RFC 4518, are in
`Charsets.PrepFacts`.
-/
