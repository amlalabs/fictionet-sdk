import RfcFormTcpUniqAnswers
import TcpLayer.Lemmas.LetGo.NoneLate

/-! # The row of a connection open in some reading of the log

What a reading says of a connection that is open now, the invariant's reading says of the connection of a
row: who closed first, whether the FIN is acknowledged, the peer's FIN, and TIME-WAIT with its start. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpLayerLetGo

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}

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

/-- The row of a connection whose FIN is acknowledged in some reading, and what both readings say. -/
theorem row_after_fin {own cs : Nat → List (Inc Msg)}
    (reads₀ : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) own (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s own l)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog l)) {inc : Inc Msg} (member : inc ∈ cs nm)
    (live : ended inc.proto = false) (acked : ourFinAcked inc.agreed inc.proto = true) :
    ∃ at_ row inc₀, ActiveRowInc deviceMtu mem laws s own l at_ row inc₀ ∧ HasFourTuple row.state ∧
      ourFinAcked inc₀.agreed inc₀.proto = true ∧
      Uniq.SaysSame inc₀.agreed inc.agreed inc₀.proto inc.proto := by
  obtain ⟨at_, row, inc₀, active, rfl, member₀, rel⟩ := row_of_open reads₀ rows reads named member live
    (by intro none_; rw [none_] at acked; cases acked)
  obtain ⟨_, _, _, trace₀⟩ := (reads₀.1 _ named).2.2.2.2.2.2.2.2 inc₀ member₀
  obtain ⟨_, _, _, trace⟩ := (reads.1 _ named).2.2.2.2.2.2.2.2 inc member
  have acked₀ := (Uniq.ourFinAcked_protoRel inc₀.agreed inc.agreed rel).trans acked
  refine ⟨at_, row, inc₀, active, ?_, acked₀, Uniq.saysSame_of_protoRel trace₀.valid_trace trace.valid_trace
    rel (rows.all_syns_ws _ named inc₀ member₀)⟩
  cases state : row.state with
  | Closed => exact absurd state active.2.1
  | Listen =>
    rw [(active.2.2.2.listen_sync state).2.2.1] at acked₀
    cases acked₀
  | _ => trivial

end TcpLayerLetGo
