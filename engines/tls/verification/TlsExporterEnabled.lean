import TlsSecretsHeld

/-! # The exporter is enabled under its old premises (decision 14)

`Step.exporter` needs `exporterMaster ≠ []` (RFC 8446 section 7.5: an
exporter is defined from exporter_master_secret; RFC 5869 section 2.3: the
PRK is at least `Hash.length` octets), like `Step.earlyExporter`. On a
reachable state that premise follows from the others
(`reachable_exporterMaster`), so the step exists whenever the connection is
up, the client's Finished is in, and the label and length are valid. -/

namespace TlsEngine

variable {w : Codec} {k : Crypto} {cfg : Config}

theorem exporter_enabled (supported : Supported w k cfg) {e : Endpoint}
    (reach : Reachable w k cfg e) (running : e.connection.failed = false)
    (client : e.connection.clientFinished = true) (label : Bytes) (context : Option Bytes)
    (length : Nat) (nonempty : 0 < label.length) (short : label.length + 6 ≤ 255)
    (ascii : ∀ b ∈ label, 0 < b.toNat ∧ b.toNat < 128)
    (fits : length ≤ 255 * e.connection.hash.length) :
    Step w k cfg e.connection (.exporter label context length) e.connection
      [.exported (exporter w k e.connection false label context length) false] :=
  .exporter _ _ _ _ running client (reachable_exporterMaster supported reach client running)
    nonempty short ascii fits

#print axioms exporter_enabled

end TlsEngine
