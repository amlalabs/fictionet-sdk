import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require protoCharsetsSpec from "../charsets"
require asn1Spec from "../asn1"
require domainNamesSpec from "../../rfc/domain-names"
-- The reference signature algorithms (RFC 8017, FIPS 186-4, RFC 8032).
require cryptoSpec from "../../core/verification/crypto-spec"

package protoX509Spec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

-- RFC 6960 §4.2.1: the OCSPResponse syntax that RFC 6066 §8 requires of a
-- stapled OCSP response.

-- RFC 6960 §3.2, §4.2.2.2: what an OCSP client confirms before it accepts a
-- response.

-- Signature and public key algorithms (RFC 3279, 4055, 5480, 5758, 8410).

-- The textual encoding of RFC 7468 (PEM).

-- Properties of the spec by itself: one value per DER encoding, a parser,
-- an encoder and a path validator that meet the contracts, and the
-- do-nothing behaviours that do not.

@[default_target] lean_lib X509Spec where
  globs := #[.andSubmodules `X509.Spec]

@[default_target] lean_lib X509Facts where
  globs := #[.andSubmodules `X509.Facts]

@[default_target] lean_lib X509Witnesses where
  globs := #[.andSubmodules `X509.Witnesses]
