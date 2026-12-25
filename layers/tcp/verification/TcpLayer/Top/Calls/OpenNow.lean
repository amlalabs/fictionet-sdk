import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Recoverable.ConnLogs

/-! # The connection a record has now -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpTop

/-- The connection a named record has after its last event, and its log then: all of it. -/
theorem open_now {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : EndpointConfig} {log : List (HostEv Msg)} {cs : Nat → List (Inc Msg)}
    {cookies : Option Cookie.Tag} {nm : Nat} {c : Inc Msg} {own : List (Ev Msg)}
    (reads : HostReads cfgOf secret tolPpm cfg log cs cookies) (named : nm ∈ names log)
    (now : current (cs nm) (subLog nm log).length = some (c, own)) : c ∈ cs nm ∧ own = c.log := by
  cases last : (cs nm).getLast? with
  | none => rw [List.getLast?_eq_none_iff.mp last] at now; cases now
  | some z =>
    rw [TcpLayerTopRecoverable.current_of_recReads_last (reads.1 nm named) last] at now
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj now)
    exact ⟨List.mem_of_getLast? last, rfl⟩

end TcpTop
