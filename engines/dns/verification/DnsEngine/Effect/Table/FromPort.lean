import FictionetEngineDns

/-! # `FromPort::test`: a UDP transmission from this port, the one place proofs read it

`fromPort_test` answers `fromPort`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Table

/-- A UDP transmission from local port `port`. -/
def fromPort (port : U16) (row : Attempt) : Bool :=
  match row.route with
  | .Udp l _ => decide (l.port = port)
  | .Tcp _ => false

theorem fromPort_test (self : table.FromPort) (row : Attempt) :
    table.FromPort.Insts.Fictionet_engine_dnsTableTestAttempt.test self row =
      ok (fromPort self row) := by
  unfold table.FromPort.Insts.Fictionet_engine_dnsTableTestAttempt.test fromPort
  split <;> (rename_i heq; rw [heq])

end DnsEffect.Table
