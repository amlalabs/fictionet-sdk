import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.ReceiveGives.LogOfCall
import TcpTwoEnds.Rules

/-! # The log of a connection is that of one end

The rules that the proof over the two logs reads (`EndOk`) are among those that the log of a connection meets
(`end_of_log`), and the log is empty while nothing is on record (`log_zero`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerReceiveGives

set_option autoImplicit false

namespace TcpTop

variable {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
  {log : List (HostEv Msg)} {cs : Nat → List (Inc Msg)} {cookies : Option Cookie.Tag} {nm : Nat} {c : Inc Msg}
  (reads : HostReads cfgOf secret tolPpm cfg log cs cookies) (named : nm ∈ names log)
include reads named

theorem end_of_log (there : c ∈ cs nm) :
    ∃ net, network c.pair = some net ∧ TwoEnds.EndOk net ((cfgOf secret).of nm) c.agreed (entries c.log) := by
  obtain ⟨net, of, -, trace⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 c there
  exact ⟨net, of, trace.1, trace.events_ok, trace.send_data, trace.send_after_close, trace.fin_after_close,
    trace.receive_data⟩

/-- Before the first event a log is empty: the first connection takes nothing over, and a later one begins behind events of the one
before. -/
theorem log_zero {k : Nat} (at_ : (cs nm)[k]? = some c) : logTo (cs nm) k c 0 = [] := by
  unfold logTo
  split
  · next first =>
    cases k with
    | zero => rw [(Uniq.first_of_recReads (reads.1 nm named) at_).2, Nat.zero_sub, List.take_zero]; rfl
    | succ k =>
      obtain ⟨b, before⟩ : ∃ b, (cs nm)[k]? = some b :=
        ⟨_, List.getElem?_eq_getElem (Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp at_).1)⟩
      obtain ⟨_, _, own, -⟩ := next_from_start reads named before at_
      rw [next_at before, own, List.length_append, List.length_singleton] at first
      omega
  · rfl

end TcpTop
