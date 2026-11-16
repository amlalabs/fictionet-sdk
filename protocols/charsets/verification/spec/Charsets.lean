import Charsets.Table
import Charsets.Repertoire
import Charsets.Normalize
import Charsets.Hangul
import Charsets.NormalizeTest
import Charsets.Prep
import Charsets.PrepFacts
import Charsets.PrepAscii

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

Preparation is not idempotent in general (`prepare_twice_differs`). It is on
ISO 646 strings (`prepare_ascii_idempotent`).

Inputs these must reject or tell apart, and the examples of RFC 4518, are in
`Charsets.PrepFacts`.
-/
