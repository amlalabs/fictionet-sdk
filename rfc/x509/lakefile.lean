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

@[default_target] lean_lib X509ProtoSpec where
  roots := #[`X509ProtoSpec, `X509Internationalized]

@[default_target] lean_lib X509Recommended

-- RFC 6960 §4.2.1: the OCSPResponse syntax that RFC 6066 §8 requires of a
-- stapled OCSP response.
@[default_target] lean_lib X509OcspResponse

-- RFC 6960 §3.2, §4.2.2.2: what an OCSP client confirms before it accepts a
-- response.
@[default_target] lean_lib X509OcspValidation

-- Signature and public key algorithms (RFC 3279, 4055, 5480, 5758, 8410).
@[default_target] lean_lib X509Algorithms

-- The textual encoding of RFC 7468 (PEM).
@[default_target] lean_lib X509Pem

@[default_target] lean_lib X509PathValidation where
  roots := #[`X509Policy, `X509PathSpec, `X509PathProofs, `X509PathUse, `X509TlsCertificate, `X509PathExamples]

@[default_target] lean_lib X509Revocation where
  roots := #[`X509CrlSpec, `X509CrlValidation]

-- Properties of the spec by itself: one value per DER encoding, a parser,
-- an encoder and a path validator that meet the contracts, and the
-- do-nothing behaviours that do not.
@[default_target] lean_lib X509Properties where
  globs := #[.andSubmodules `X509Properties]
