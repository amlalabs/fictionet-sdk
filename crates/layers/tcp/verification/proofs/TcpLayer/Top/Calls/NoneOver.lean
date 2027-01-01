import TcpLayer.Lemmas.Late.Quiet
import TcpLayer.Lemmas.Late.UserTimeout
import TcpLayer.Lemmas.RowsInvPlus.Host.PullUp
import TcpLayer.Top.Calls.OpenNow
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Join.NamesSettle
import TcpLayer.Top.Join.TimersRun
import TcpLayer.Top.Wake.Rests

/-! # No connection past its two MSL or its user timeout

`Tcp::run_timers` leaves none. A pull of a report and a settlement make none. Where there is none, no connection of
the host's log is in TIME-WAIT for two MSL or more (RFC 9293 3.6.1), nor past its user timeout (3.10.8), under every
reading of the log. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLetGo

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s after : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {t : U64}
  {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)} {sizes : Option RowPlaces}

/-- At `t` no open connection is over. -/
def NoneOver (mem : memory.Memory M Bf Rn Rw Ow) (t : U64) (s : Tcp M Bf Rn Rw Ow) : Prop :=
  ∀ i row, SlotSome mem s i row → row.state ≠ .Closed → TcpLayerTimersRun.NotOver t row

/-- After `run_timers` there is none at the time of the call. -/
theorem run_timers_none_over (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {now : U64}
    (early : now.val < U64.max) (run : Tcp.run_timers mem s now = ok after) : NoneOver mem now after := by
  obtain ⟨last, _, ran, -, -, -, -, clock, notOver⟩ := run_timers_keeps_settle now rel
  obtain rfl := Library.ok_inj (ran.symm.trans run)
  have later : now.val ≤ last.clock.val := by rw [clock]; unfold Rfc.clock callTime; omega
  intro i row slot _
  obtain ⟨⟨timeWait, timeout⟩, halfOpen⟩ := notOver i row slot
  refine ⟨⟨fun state => later.trans_lt (timeWait state), later.trans_lt timeout⟩, Bool.eq_false_iff.mpr fun over => ?_⟩
  obtain ⟨half, set_, resent, sent, past⟩ := (TcpEffect.halfOpenOver_iff row now).mp over
  exact Bool.eq_false_iff.mp halfOpen ((TcpEffect.halfOpenOver_iff row last.clock).mpr
    ⟨half, set_, resent, sent, by omega⟩)

/-- A pull writes the reports of a row alone. -/
theorem NoneOver.of_pull (none_ : NoneOver mem t s)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {now : U64} {up}
    (run : pull mem s now = ok (up, after)) : NoneOver mem t after := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, witness⟩ := base.witness
  obtain ⟨_, _, _, ran, -, -, -, -, frame, -⟩ := TcpLayerTopRowsInvPlusHost.pull_step_plus_at now base witness
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans run)
  intro i row slot open_
  obtain ⟨old, prior, _, rfl⟩ := frame i row slot
  exact none_ i old prior open_

/-- The place a settlement clears is CLOSED, and every other place stays. -/
theorem NoneOver.of_settle (none_ : NoneOver mem t s)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {at_ : Usize} {did : Bool}
    (run : settleWith mem memoryOf s at_ sizes = ok (did, after)) : NoneOver mem t after := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, -, rows, -⟩ := base.witness
  rcases settle_rows laws (rows.rows.count_ok.imp fun _ => And.left) run with ⟨-, rfl, -⟩ | ⟨-, cleared, -⟩ | ⟨-, -, -, step⟩
  · exact none_
  · intro i row slot open_
    by_cases here : i = at_
    · subst here
      exact absurd (cleared.closed row slot) open_
    · exact none_ i row ((cleared.elsewhere i row here).mp slot) open_
  · intro i row slot open_
    obtain ⟨old, prior, rfl | ⟨-, _, _, _, rfl⟩⟩ := step.rows.back i row slot
    · exact none_ i _ prior open_
    · exact none_ i old prior open_

section readings

variable (none_ : NoneOver mem t s) (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
  {cs : Nat → List (Inc Msg)}
  (reads : HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
    (toHostLog (project l)) cs (tcpCookieTags cookieKey))
  {nm : Nat} (named : nm ∈ names (toHostLog (project l))) {c : Inc Msg} {log : List (Ev Msg)}
  (now_ : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log))
  (live : ended (proj (entries log)) = false)

include none_ rel reads named now_ live

/-- **Then no connection of the log is in TIME-WAIT for two MSL.** -/
theorem NoneOver.time_wait (waits : timeWait c.agreed (proj (entries log)) = true) :
    t.val < twAnchor c.agreed (proj (entries log)) + 2 * mslMs := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨member, rfl⟩ := open_now reads named now_
  exact time_wait_not_over_of_rows base.toRel reads named member live waits fun i row slot state =>
    (none_ i row slot (by rw [state]; nofun)).1.1 state

/-- **Nor is one past its user timeout**, when `t` is the clock of the host or later. -/
theorem NoneOver.user_timeout (clock : s.clock.val ≤ t.val) (near : t.val < seq.FAR.val) {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    (took : TookScale option c.agreed (proj (entries log))) :
    userTimeoutExpiredAt c.agreed (entries log) t.val = false := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨member, rfl⟩ := open_now reads named now_
  exact unexpired_in_readings base reads named member live first took
    fun own reads₀ rows notBefore due i row inc₀ active four _ =>
      have notOver := none_ i row active.1 active.2.1
      user_timeout_row base.toRel clock near reads₀ rows notBefore due active four
        (fun _ => notOver.1.2) fun over => absurd over (by rw [notOver.2]; nofun)

end readings

end TcpTop

#print axioms TcpTop.run_timers_none_over
#print axioms TcpTop.NoneOver.time_wait
#print axioms TcpTop.NoneOver.user_timeout
