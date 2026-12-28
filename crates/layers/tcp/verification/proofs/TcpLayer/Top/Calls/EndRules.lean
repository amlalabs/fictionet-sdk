import TcpLayer.Inv.TopInv.TaggedList
import TcpTwoEnds.Rules

/-! # The log of a connection is that of one end

The rules that the proof over the two logs reads (`EndOk`) are among those that the log of a connection meets. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpTop

theorem end_of_log {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv Msg)} {cs : Nat → List (Inc Msg)} {cookies : Option Cookie.Tag} {nm : Nat} {c : Inc Msg}
    (reads : HostReads cfgOf secret tolPpm cfg log cs cookies) (named : nm ∈ names log)
    (there : c ∈ cs nm) :
    ∃ net, network c.pair = some net ∧ TwoEnds.EndOk net (cfgOf secret) c.agreed (entries c.log) := by
  obtain ⟨net, of, -, trace⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 c there
  exact ⟨net, of, trace.1, trace.events_ok, trace.send_data, trace.send_after_close, trace.fin_after_close,
    trace.receive_data⟩

end TcpTop
