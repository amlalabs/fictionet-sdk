import TcpLayer.Lemmas.Late.Clock
import TcpLayer.Lemmas.Late.ClosedWait
import TcpLayer.Lemmas.Late.Connection
import TcpLayer.Lemmas.Late.ProbeDue
import TcpLayer.Lemmas.Late.StoppedRow
import TcpLayer.Top.Calls.OpenNow
import TcpLayer.Top.Wake.PutOff

/-! # TCP's wake comes no later than a window probe is late

RFC 9293 3.8.6.1: "The transmitting host SHOULD send the first zero-window probe when a zero window has existed for the
retransmission timeout period (SHLD-29) [...], and SHOULD increase exponentially the interval between successive probes
(SHLD-30)". `wake_by_probe`: when data or a FIN has waited behind a closed window with nothing in flight since the entry
`e`, the wake is no later than the timeout after `e` and the time that `spacedProbe` gives for the next probe, unless
the hold of an ECN-Echo is not over by then (RFC 3168 6.1.2), R2 has stopped the probes (RFC 9293 3.8.3 (c)) or the layer
below put the connection off. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLetGo TcpLayerRtoWhole TcpLayerEcnEcho

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {w : U64}

/-- The wake is 0, or no later than a time that ends the hold of an echo, lies within the timeout after `e`, is that of
the next probe or ends the wait of probes that R2 stopped, unless the connection is put off. That time is no later than the longest timeout after the host's clock. -/
private theorem wake_or_put_off (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.wake s = ok w) (early : s.clock.val < U64.max / 2) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project l))) {c : Inc Msg} {log : List (Ev Msg)}
    (now_ : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log))
    (live : ended (proj (entries log)) = false) {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    (took : TookScale option c.agreed (proj (entries log))) {k : Nat} {e : Entry Msg}
    (stood : StoodFrom (WaitsClosed c.agreed) (entries log) (k + 1)) (from_ : (entries log)[k]? = some e) :
    (w.val = 0 ∨ ∃ due : Nat, w.val ≤ due ∧ due ≤ s.clock.val + 60000 ∧
      (EchoHoldsUntil tcpEndpointConfig.rto c.agreed (entries log) due ∨
        (due : Rat) ≤ e.time + wholeRto tcpEndpointConfig.rto c.agreed (entries log) ∨
        (due : Rat) ≤ spacedProbe tcpEndpointConfig.rto c.agreed (entries log) ∨
        ∀ t, s.clock.val ≤ t → t < due → ProbeStoppedByR2 c.agreed (entries log) t)) ∨ PutOff mem s nm := by
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨member, rfl⟩ := open_now reads named now_
  have host := inv.toRel
  obtain ⟨own, reads₀, rows, notBefore, due⟩ := inv.witness
  obtain ⟨i, row, inc, active, rfl, four, waits, ⟨j, shut, there⟩, probes, whole, held, stops⟩ :=
    TcpLayerLate.row_of_closed_wait host reads₀ rows.rows reads named member live first took stood from_
  by_cases putOff : RowPutOff s row
  · exact .inr ⟨putOff.2, i, row, active.1, rfl, active.2.1, putOff.1⟩
  left
  obtain ⟨timers, now⟩ := (wake_row rows.rows host.host_queue active.1 active.2.1 run).1 putOff
  rw [notBefore.timers_wake_eq i row active.1] at timers
  have clock := host.clock_inv.row_now_le i row active.1
  have clause := due.window_waits i row inc active
  have wf := (rows.rows.slot_wf i row active.1).connected four
  have most := (active.2.2.2.rto_sync four).2.2
  rw [whole] at most
  have open_ : row.state ≠ .TimeWait := fun over => TcpLayerNothingLeft.not_dataWaits_timeWait active.2.2.2 four wf over
    (TcpLayerTopCloseArriveCommon.timeWait_send_clean reads₀ rows.rows notBefore active over).2.2.1 waits.1
  have asked := clause.asked open_ ⟨⟨waits.1.1, waits.1.2.1⟩, waits.2⟩
  rw [probes.1, probes.2] at asked
  have timed := clause.closed open_ waits
  obtain ⟨_, -, -, -, times, -⟩ := (reads.1 _ named).2.2.2.2.2.2.2.2 c member
  obtain ⟨due, goes, soon, by_⟩ := TcpLayerLate.probe_due timed probes.1 asked
    (clause.since open_ true j e shut there) (wf.una_since.trans clock) times
    (TcpLayerTopCloseHelpers.entries_time_le_of_host reads named member host.clock_inv.host_time_le) early rfl wf.rto_max most
  rcases goes with owes | kept | goes | stopped
  · exact .inl (now (TcpLayerLate.owes_now host rows.rows active four waits.1 owes))
  · obtain ⟨ends, echo⟩ := TcpLayerLate.hold_ends host rows active four waits.1 kept
    exact .inr ⟨_, by omega, ends, .inl (held echo)⟩
  · exact .inr ⟨due, by omega, soon, .inr (by_.imp_right .inl)⟩
  · obtain ⟨again, timer, by_, reached⟩ := TcpLayerLate.stopped_until_timer host rows.rows active four open_ waits timed stopped
    refine .inr ⟨again, by rcases timer with rfl | rfl <;> omega, by_.le_clock ?_, .inr (.inr (.inr fun t passed ahead =>
      have ⟨unanswered, hit⟩ := reached t (clock.trans passed)
      stops by_ ahead unanswered hit))⟩
    exact TcpLayerTopRecoverable.entries_time_le_of_hostReads reads₀ host.clock_inv.host_time_le named inc
      (List.mem_of_getLast? active.2.2.1)

theorem wake_by_probe (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.wake s = ok w)
    (early : (tcpForm config key cookieKey deviceMtu).clock l 0#u64 < U64.max / 2) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project l))) {c : Inc Msg} {log : List (Ev Msg)}
    (now_ : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log))
    (live : ended (proj (entries log)) = false) {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    (took : TookScale option c.agreed (proj (entries log))) {k : Nat} {e : Entry Msg}
    (stood : StoodFrom (WaitsClosed c.agreed) (entries log) (k + 1)) (from_ : (entries log)[k]? = some e) {t : Nat}
    (over : (e.time : Rat) + wholeRto tcpEndpointConfig.rto c.agreed (entries log) ≤ t)
    (spaced : spacedProbe tcpEndpointConfig.rto c.agreed (entries log) ≤ t)
    (passed : (tcpForm config key cookieKey deviceMtu).clock l 0#u64 ≤ t)
    (may : ¬ ProbeStoppedByR2 c.agreed (entries log) t)
    (free : ¬ EchoHoldsUntil tcpEndpointConfig.rto c.agreed (entries log) t) : w.val ≤ t ∨ PutOff mem s nm := by
  rw [clock_of_rel rel, show callTime 0#u64 = 0 from rfl, Nat.max_zero] at early passed
  refine (wake_or_put_off rel run early reads named now_ live first took stood from_).imp_left ?_
  rintro (zero | ⟨due, by_, -, ⟨i, x, m, came, echo, ends, quiet⟩ | soon | soon | stops⟩)
  · omega
  · refine by_.trans (Nat.le_of_not_lt fun past => free ⟨i, x, m, came, echo, le_trans ?_ ends, quiet⟩)
    exact_mod_cast past.le
  · exact by_.trans (by exact_mod_cast soon.trans over)
  · exact by_.trans (by exact_mod_cast soon.trans spaced)
  · exact by_.trans (Nat.le_of_not_lt fun ahead => may (stops t passed ahead))

/-- There is such a wake, whatever the time. -/
theorem wake_set_by_probe (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.wake s = ok w) {cs : Nat → List (Inc Msg)}
    (early : (tcpForm config key cookieKey deviceMtu).clock l 0#u64 < U64.max / 2)
    (reads : HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project l))) {c : Inc Msg} {log : List (Ev Msg)}
    (now_ : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log))
    (live : ended (proj (entries log)) = false) {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    (took : TookScale option c.agreed (proj (entries log))) {k : Nat} {e : Entry Msg}
    (stood : StoodFrom (WaitsClosed c.agreed) (entries log) (k + 1)) (from_ : (entries log)[k]? = some e) :
    w.val ≠ U64.max ∨ PutOff mem s nm := by
  rw [clock_of_rel rel, show callTime 0#u64 = 0 from rfl, Nat.max_zero] at early
  have := U64.max_eq
  refine (wake_or_put_off rel run early reads named now_ live first took stood from_).imp_left ?_
  rintro (zero | ⟨due, by_, most, -⟩) <;> omega

end TcpTop
