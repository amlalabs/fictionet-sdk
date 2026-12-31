import RfcFormTcpUniq
import TcpLayer.Lemmas.Data.Align.AckDeadlinesAndFreshOfRecoverable

/-! # A record that ended met its ACK deadlines in every log that can still be finished -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopRecoverable

theorem closed_ack_of_recoverable {Message Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {cookies : Option Cookie.Tag} {settled : Nat → Nat → Prop}
    {l : List (CallsEv Message)} {cs : Nat → List (Inc Message)} {t nm : Nat} {c : Inc Message}
    (reads : HostReads cfgOf secret tolPpm cfg (toHostLog l) cs cookies)
    (reopened : Uniq.AllReopenClean (cs nm)) (listened : Uniq.AllListenStartClean (cs nm))
    (scales : Uniq.SynsWsConsistent c.proto) (times : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t)
    (rec : (HostCalls.form Message cfgOf secret tolPpm cfg cookies settled).Recoverable l t)
    (named : nm ∈ names (toHostLog l)) (member : c ∈ cs nm) (over : ended c.proto = true) :
    AckDeadlinesOkCalls l nm c.agreed c.proto ∧ FinishedAckOkCalls l nm c.agreed c.proto := by
  have acks := Uniq.ackDeadlinesOkCalls_of_recoverable reads times rec named reopened listened member scales
  obtain ⟨_, -, -, trace⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 c member
  exact ⟨acks, TcpLayerTopDataAlign.finishedAckOkCalls_of_ended_ackDeadlines trace.2.2.2.2.1 over acks⟩

end TcpLayerTopRecoverable
