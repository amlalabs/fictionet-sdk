import TlsTrace.Traces.Public.Cloudflare

/-! Corrupted copies of a captured HelloRetryRequest exchange. A
HelloRetryRequest does not start handshake encryption (RFC 8446 4.1.4): a
protected handshake record after it and before the real ServerHello is
rejected, while the capture itself (second ClientHello in the clear)
conforms (`cloudflareHrr_verdict`). -/

namespace TlsTrace.NegativeRetry
open TlsTrace.Traces.Public.Cloudflare

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- ClientHello, HelloRetryRequest and change_cipher_spec, then the server's
protected flight without the second ClientHello and the ServerHello. -/
def protectedAfterRetry : List Record := cloudflareHrr.take 3 ++ (cloudflareHrr.drop 6).take 1

theorem protected_after_retry : ¬ Conforms protectedAfterRetry := by decide +kernel
theorem protected_after_retry_clause : Failure.recordPhase 3 ∈ failures protectedAfterRetry := by
  decide +kernel

/-- A second HelloRetryRequest in place of the ServerHello (RFC 8446 4.1.4: a
client receiving a second HelloRetryRequest aborts). -/
def secondRetry : List Record := cloudflareHrr.take 5 ++ (cloudflareHrr.drop 1).take 1

theorem second_retry : ¬ Conforms secondRetry := by decide +kernel
theorem second_retry_clause : Failure.handshakeOrder 5 2 ∈ failures secondRetry := by
  decide +kernel

end TlsTrace.NegativeRetry
