import TcpLayer.Lemmas.Late.Connection
import TcpLayer.Lemmas.Late.RowWake
import TcpLayer.Top.Wake.PutOff

/-! # The wake comes no later than an ACK or a TIME-WAIT is over

Under every reading of the log. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpLayerLetGo

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {w : U64}

/-- An ACK is not 500 ms late before the wake, unless the layer below put the connection off at the
host's clock. -/
theorem wake_before_late_ack (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.wake s = ok w) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog l)) {inc : Inc Msg} (member : inc ∈ cs nm)
    (live : ended inc.proto = false) {i : Nat} {x : Rx} (owed : Unacked inc i x) :
    w.val ≤ x.t + ackDelayMs ∨ TcpTop.PutOff mem s nm := by
  obtain ⟨own, reads₀, rows, notBefore, due⟩ := rel.witness
  obtain ⟨at_, row, inc₀, active, rfl, owed₀⟩ := row_owes reads₀ rows reads named member live owed
  obtain ⟨open_, connected, sent, where_⟩ :=
    due.ack_deadline_armed at_ row inc₀ i x active owed₀.1 owed₀.2.1 owed₀.2.2
  by_cases putOff : RowPutOff s row
  · exact .inr ⟨putOff.2, at_, row, active.1, rfl, open_, putOff.1⟩
  left
  obtain ⟨timers, now⟩ := (wake_row rows rel.host_queue active.1 open_ run).1 putOff
  rcases where_ with ⟨ack, owes⟩ | ⟨_, bit, _⟩ | ⟨_, inTime⟩
  · rw [now (.inl ⟨fun p plan => TcpLayerTopTimersPlan.ack_owed_plan_not_nothing mem row p plan ack
      open_ connected sent, owes⟩)]; exact Nat.zero_le _
  · rw [now (.inr bit)]; exact Nat.zero_le _
  · have wakes := notBefore.timers_wake_eq at_ row active.1
    omega

/-- The wake is not later than two MSL after a connection entered TIME-WAIT, or entered it again. -/
theorem wake_before_time_wait_over (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.wake s = ok w) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog l)) {inc : Inc Msg} (member : inc ∈ cs nm)
    (live : ended inc.proto = false) (waits : timeWait inc.agreed inc.proto = true) :
    w.val ≤ twAnchor inc.agreed inc.proto + 2 * mslMs := by
  obtain ⟨own, reads₀, rows, notBefore, -⟩ := rel.witness
  have acked : ourFinAcked inc.agreed inc.proto = true := by
    simp only [timeWait, Bool.and_eq_true] at waits; exact waits.1.2
  obtain ⟨at_, row, inc₀, active, four, -, same⟩ := row_after_fin reads₀ rows reads named member live acked
  have state : row.state = .TimeWait := by
    have said := (active.2.2.2.state_sync four).1
    rw [same.timeWait, waits] at said
    cases state : row.state <;> rw [state] at said <;> simp at said ⊢
  have exact_ := notBefore.time_wait_exact at_ row inc₀ active state
  rw [same.anchor] at exact_
  have wakes := notBefore.timers_wake_eq at_ row active.1
  have over := exact_.1
  have row_ := wake_row rows rel.host_queue active.1 active.2.1 run
  by_cases putOff : RowPutOff s row
  · have after := (rel.host_queue.deferred_timers at_ row active.1 active.2.1 putOff.1).closing.lt_anchor state exact_
    have := (row_.2 putOff).1
    have := TcpEffect.dueAfter_le s.deferred_at wakes
    omega
  · have := (row_.1 putOff).1
    omega

end TcpLayerLetGo
