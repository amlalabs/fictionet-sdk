import CoreProofs.Lemmas.RowsAgree
import TcpLayer.Lemmas.Late.Quiet
import TcpLayer.Lemmas.RowsInvPlus.Host.PullUp
import TcpLayer.Top.Calls.OpenNow
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Join.NamesSettle
import TcpLayer.Top.Join.TimersRun

/-! # No row in TIME-WAIT past its two MSL

`Tcp::run_timers` leaves none. A pull of a report and a settlement make none. Where there is none, no connection of
the host's log is in TIME-WAIT for two MSL or more (RFC 9293 3.6.1), under every reading of the log. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s after : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {t : Nat}

/-- Every row in TIME-WAIT has the end of its two MSL after `t`. -/
def NoTimeWaitOver (mem : memory.Memory M Bf Rn Rw Ow) (t : Nat) (s : Tcp M Bf Rn Rw Ow) : Prop :=
  ∀ i row, SlotSome mem s i row → row.state = .TimeWait → t < row.timers.time_wait.val

/-- After `run_timers` there is none past the time of the call. -/
theorem run_timers_time_wait (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {now : U64}
    (run : Tcp.run_timers mem s now = ok after) :
    NoTimeWaitOver mem ((tcpForm config key cookieKey deviceMtu).clock l now) after := by
  obtain ⟨_, _, ran, -, -, -, -, clock, notOver⟩ := run_timers_keeps_settle now rel
  obtain rfl := Library.ok_inj (ran.symm.trans run)
  exact fun i row slot waits => clock ▸ (notOver i row slot).1 waits

/-- Tables that read the same hold the same rows. -/
theorem NoTimeWaitOver.of_rows {rows : Rw}
    (same : Machines.Storage.RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst rows s.rows)
    (none_ : NoTimeWaitOver mem t s) : NoTimeWaitOver mem t { s with rows } := by
  rintro i row ⟨n, count, inside, read⟩
  exact none_ i row ⟨n, (same.count ▸ count :), inside, (same.row i ▸ read :)⟩

/-- A pull writes the reports of a row alone. -/
theorem NoTimeWaitOver.of_pull (none_ : NoTimeWaitOver mem t s)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {now : U64} {up}
    (run : (tcpTakes mem).pull s now = ok (up, after)) : NoTimeWaitOver mem t after := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, witness⟩ := base.witness
  obtain ⟨_, _, _, ran, -, -, -, -, frame, -⟩ := TcpLayerTopRowsInvPlusHost.pull_step_plus_at now base witness
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans run)
  intro i row slot waits
  obtain ⟨old, prior, _, rfl⟩ := frame i row slot
  exact none_ i old prior waits

/-- The place a settlement clears is CLOSED, and every other place stays. -/
theorem NoTimeWaitOver.of_settle (none_ : NoTimeWaitOver mem t s)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {at_ : Usize} {did : Bool}
    (run : Tcp.settle mem s at_ = ok (did, after)) : NoTimeWaitOver mem t after := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, -, rows, -⟩ := base.witness
  rcases settle_rows laws (rows.rows.count_ok.imp fun _ => And.left) run with ⟨-, rfl, -⟩ | ⟨-, cleared, -⟩
  · exact none_
  · intro i row slot waits
    by_cases here : i = at_
    · subst here
      exact nomatch (cleared.closed row slot).symm.trans waits
    · exact none_ i row ((cleared.elsewhere i row here).mp slot) waits

/-- **Then no connection of the log is in TIME-WAIT for two MSL**, under every reading of the log. -/
theorem NoTimeWaitOver.ends (none_ : NoTimeWaitOver mem t s)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project l))) {c : Inc Msg} {log : List (Ev Msg)}
    (now_ : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log))
    (live : ended (proj (entries log)) = false)
    (waits : timeWait c.agreed (proj (entries log)) = true) :
    t < twAnchor c.agreed (proj (entries log)) + 2 * mslMs := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨member, rfl⟩ := open_now reads named now_
  exact TcpLayerLetGo.time_wait_not_over_of_rows base.toRel reads named member live waits none_

end TcpTop
