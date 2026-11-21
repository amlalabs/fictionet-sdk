import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require protoCharsetsSpec from "../charsets"
require protoX509Spec from "../x509"

package protoTlsSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib TlsProtoSpec

-- What RFC 8446 makes the inputs of TlsProtoSpec: secure random values
-- (4.1.2, 4.1.3, 4.6.1), X.509 chain validation (4.4.2.4, RFC 5280 6.1,
-- RFC 9525 6) and the key schedule (7.1 to 7.5), and the connection run
-- relation ConnectionRunOk over them (TlsConnectionRun).
@[default_target] lean_lib TlsConnectionInputs where
  roots := #[`TlsRandom, `TlsCertificateValidation, `TlsKeySchedule, `TlsConnectionRun]
-- The SHOULD and RECOMMENDED rules beside the MUST rules of TlsProtoSpec.
@[default_target] lean_lib TlsShould

-- Real-world departures from RFC 8446 as named relaxations (OBSERVED.md).
-- The protocol spec does not import it.
@[default_target] lean_lib TlsObserved

-- Properties of the spec by itself: the wire format has one meaning, the
-- handshake machine never sticks and completes under fairness, and the
-- runtime relation with its duties (RuntimeStopOk) is met by a real
-- handshake and not by an endpoint that stops while it owes an action;
-- the chain verdict TLS acts on is rfc/x509's; the bound crypto functions
-- have the RFC's lengths and the AEAD opens what it seals; the (EC)DHE
-- agreement gives the secret the form RFC 8446 7.4 states; a connection
-- (ConnectionOk) owes on the wire what its runtime trace owes, and a client
-- that sends its first flight meets it.
@[default_target] lean_lib TlsProperties where
  roots := #[`TlsWire, `TlsHandshakeMachine, `TlsRuntimeStop, `TlsCryptoLengths,
    `TlsDheAgreement, `TlsConnectionStop, `TlsConnectionSatisfiable]
