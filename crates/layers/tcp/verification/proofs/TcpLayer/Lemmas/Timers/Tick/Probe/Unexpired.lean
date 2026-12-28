import TcpLayer.Lemmas.Timers.Tick.Probe.ExpiredReads
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc

/-! # The user timeout of a record at the probe step of a tick

`idle_due` closes a row whose user timeout has run out before the tick looks at another timer. So at the probe step
the user timeout of the row's record has not run out (`Unexpired`), whatever the tick's other timers logged. -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickRow (TimeoutAhead WaitsAgree)

set_option autoImplicit false

namespace TcpLayerTopTimersTickProbe

/-- The user timeout of the last record has not run out at `now`. -/
def Unexpired (records : List (Inc Msg)) (now : U64) : Prop :=
  ∀ inc, records.getLast? = some inc → userTimeoutExpiredAt inc.agreed (entries inc.log) now.val = false

/-- The last record gained entries of timers, no more. -/
def TimersLogged (before after : List (Inc Msg)) : Prop :=
  ∀ inc', after.getLast? = some inc' → ∃ inc es, before.getLast? = some inc ∧ inc'.agreed = inc.agreed ∧
    entries inc'.log = entries inc.log ++ es ∧ ∀ e ∈ es, TimerOnly e

theorem TimersLogged.refl (records : List (Inc Msg)) : TimersLogged records records :=
  fun inc last => ⟨inc, [], last, rfl, (List.append_nil _).symm, fun _ none_ => absurd none_ List.not_mem_nil⟩

theorem TimersLogged.of_snoc {pre : List (Inc Msg)} {inc inc' : Inc Msg} {es : List (Entry Msg)}
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ es)
    (timers : ∀ e ∈ es, TimerOnly e) : TimersLogged (pre ++ [inc]) (pre ++ [inc']) := by
  intro found last
  rw [List.getLast?_concat] at last
  cases last
  exact ⟨inc, es, List.getLast?_concat, agreed, log, timers⟩

/-- At the probe step the user timeout of a synchronized row, ahead before the tick, has not run out. -/
theorem unexpired_of_ahead {Bf Rn : Type} {bR : core.convert.AsRef Bf (Slice U8)}
    {bM : core.convert.AsMut Bf (Slice U8)} {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)} {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM} {deviceMtu : U32} {l : List (CallsEv Msg)} {nm : Nat}
    {row : conn.Conn Bf Rn} {now : U64} {before after : List (Inc Msg)}
    (matched : ∀ inc, before.getLast? = some inc → RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (four : HasFourTuple row.state) (notTw : row.state ≠ .TimeWait) (notReceived : row.state ≠ .SynReceived)
    (timeout : TimeoutAhead row now) (waits : ∀ inc, before.getLast? = some inc → WaitsAgree row inc)
    (logged : TimersLogged before after) : Unexpired after now := by
  intro inc' last
  obtain ⟨inc, es, last, agreed, log, timers⟩ := logged inc' last
  have matched := matched inc last
  have opened (half : TcpEffect.halfOpenPassive row = true) : False :=
    notReceived ((TcpEffect.halfOpenPassive_iff row).mp half).1
  have stays : relistens inc.agreed (proj (entries inc.log)) = false := by
    have phase : phase inc.agreed (proj (entries inc.log)) = rowPhase row := matched.phase_eq
    unfold relistens
    rw [phase]
    unfold rowPhase
    cases state : row.state <;> first | exact absurd state notReceived | rfl | (split_ifs <;> rfl)
  rw [agreed, log]
  exact userTimeoutExpiredAt_append_timerOnly _ _ _ timers _ (.inl stays)
    (TcpLayerTopTimersTickRow.userTimeoutExpiredAt_eq_false_of_not_reached matched four notTw timeout (waits inc last)
      (fun half => (opened half).elim) fun half => (opened half).elim)

end TcpLayerTopTimersTickProbe
