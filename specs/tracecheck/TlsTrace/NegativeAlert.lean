import TlsTrace.Traces.Public.Cloudflare
import TlsTrace.Observed

/-! The alert clause of `RecordPhaseOk` (RFC 8446 6, the alert arm of
`Tls.RecordKeyOk`) on alerts added to a captured exchange. `cloudflareKeep`
is ClientHello (0), ServerHello (1), change_cipher_spec (2), the server's
protected flight up to its Finished (3), then the client's
change_cipher_spec (4) and Finished (5), and conforms
(`cloudflareKeep_verdict`). -/

namespace TlsTrace.NegativeAlert
open TlsObserved TlsTrace.Traces.Public.Cloudflare

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- An unprotected alert record. -/
def plainAlert (fromServer : Bool) (description : UInt8) : Record :=
  { fromServer, header := [0x15, 0x03, 0x03, 0x00, 0x02], kind := 21,
    fragment := [2, description] }

/-- A protected alert record: two octets, the inner type and a 16-octet tag. -/
def protectedAlert (fromServer : Bool) (description : UInt8) : Record :=
  { fromServer, header := [0x17, 0x03, 0x03, 0x00, 0x13], kind := 21,
    fragment := [2, description] }

/-- The client answers the server's flight with an unprotected
bad_certificate, as OpenSSL 3.0.13 s_client does: it holds its handshake
key, so the alert must be protected. -/
def clientPlainAfterHello : List Record := cloudflareKeep.take 4 ++ [plainAlert false 0x2a]

theorem client_plain_after_hello : ¬ Conforms clientPlainAfterHello := by decide +kernel
theorem client_plain_after_hello_clause :
    Failure.plaintextAlertAfterServerHello 4 ∈ failures clientPlainAfterHello := by decide +kernel

/-- The same alert protected passes the clause. -/
theorem client_protected_after_hello :
    RecordPhaseOk (cloudflareKeep.take 4) (protectedAlert false 0x2a) := by decide +kernel

/-- The plaintextHandshakeAlert relaxation allows the unprotected one. -/
theorem client_plain_after_hello_observed :
    ObservedPhaseOk [.plaintextHandshakeAlert] (cloudflareKeep.take 4) (plainAlert false 0x2a) := by
  decide +kernel

/-- The server aborts after its ServerHello with an unprotected alert. -/
def serverPlainAfterHello : List Record := cloudflareKeep.take 3 ++ [plainAlert true 0x50]

theorem server_plain_after_hello : ¬ Conforms serverPlainAfterHello := by decide +kernel
theorem server_plain_after_hello_clause :
    Failure.plaintextAlertAfterServerHello 3 ∈ failures serverPlainAfterHello := by decide +kernel

/-- The relaxation covers client alerts only. -/
theorem server_plain_after_hello_not_observed :
    ¬ ObservedPhaseOk [.plaintextHandshakeAlert] (cloudflareKeep.take 3) (plainAlert true 0x50) := by
  decide +kernel

/-- A server alert before its ServerHello is unprotected (the captured
handshake_failure refusals), and a protected one is rejected. -/
theorem server_plain_before_hello :
    RecordPhaseOk (cloudflareKeep.take 1) (plainAlert true 0x28) := by decide +kernel
theorem server_protected_before_hello :
    ¬ RecordPhaseOk (cloudflareKeep.take 1) (protectedAlert true 0x28) := by decide +kernel

/-- A protected client alert before any ServerHello would be under the
early key, but this ClientHello offers no early data. -/
def clientProtectedBeforeHello : List Record := cloudflareKeep.take 1 ++ [protectedAlert false 0x50]

theorem client_protected_before_hello : ¬ Conforms clientProtectedBeforeHello := by decide +kernel
theorem client_protected_before_hello_clause :
    failures clientProtectedBeforeHello =
      [.recordPhase 1, .incompleteHandshake, .missingCloseAlert true] := by decide +kernel

/-- After the server's Finished its alerts are under its application key. -/
def serverPlainAfterFinished : List Record := cloudflareKeep.take 14 ++ [plainAlert true 0]

theorem server_plain_after_finished_clause :
    Failure.plaintextAlertAfterServerHello 14 ∈ failures serverPlainAfterFinished := by
  decide +kernel

/-- An abort that `Aborts` accepts: the client's protected bad_certificate
after the server's flight, as the last record. -/
def clientAbort : List Record := cloudflareKeep.take 4 ++ [protectedAlert false 0x2a]

theorem client_abort : Aborts clientAbort := by decide +kernel

/-- `Aborts` rejects the unprotected alert, a closure alert, and a record
after the alert. -/
theorem client_abort_plain : ¬ Aborts clientPlainAfterHello := by decide +kernel
theorem client_abort_close :
    abortFailures (cloudflareKeep.take 4 ++ [protectedAlert false 0]) = [.notEndedByFatalAlert] := by
  decide +kernel
theorem client_abort_then_record :
    abortFailures (clientAbort ++ (cloudflareKeep.drop 7).take 1) = [.notEndedByFatalAlert] := by
  decide +kernel

/-- A completed handshake is outside `Aborts`. -/
theorem completed_not_abort :
    Failure.handshakeCompleted ∈ abortFailures (cloudflareKeep.take 6 ++ [protectedAlert false 0x50]) := by
  decide +kernel

end TlsTrace.NegativeAlert
