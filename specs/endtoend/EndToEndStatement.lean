import Connections

namespace EndToEnd

/-- Release statement. Executions are histories of the concrete driver's
calls from setup, including arbitrary hostile input and finite prefixes.
The existential is a scheduled run of the same driver from that setup. -/
def DnsEndToEnd (executes : History → Prop) (outside : NetworkSpec.Port → Prop) : Prop :=
  AdmitsIngress executes ∧
  (∀ h, executes h → Timely 0 0 h.calls ∧ Conforms h ∧ Connected h ∧
    (∀ o ∈ (udpCalls h).map Prod.snd, o.OnWireAt [serverAddress] udpConfig.requireChecksum) ∧
    h.persisted = h.calls.flatMap capture ∧
    (Attachment outside h → NoEgress h)) ∧
  ∃ h, executes h ∧ Controls h

end EndToEnd
