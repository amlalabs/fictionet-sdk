import TcpLayer.Lemmas.Late.Clock
import TcpLayer.Lemmas.Late.ClosedWait
import TcpLayer.Lemmas.Late.Connection
import TcpLayer.Top.Wake.PutOff

/-! # TCP's wake comes no later than a window probe is late

RFC 9293 3.8.6.1 (SHLD-29): "The transmitting host SHOULD send the first zero-window probe when a zero window has
existed for the retransmission timeout period". `wake_by_probe`: when data or a FIN has waited behind a closed window
with nothing in flight since the entry `e`, the wake is no later than the timeout after `e`, unless the hold of an
ECN-Echo is not over by then (RFC 3168 6.1.2) or the layer below put the connection off. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLetGo TcpLayerRtoWhole TcpLayerEcnEcho

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {w : U64}

/-- The wake is 0, or no later than a time that ends the hold of an echo or lies within the timeout after `e`, unless
the connection is put off. That time is no later than the longest timeout after the host's clock. -/
private theorem wake_or_put_off (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.wake s = ok w) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project l))) {c : Inc Msg} {log : List (Ev Msg)}
    (now_ : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log))
    (live : ended (proj (entries log)) = false) {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    (took : TookScale option c.agreed (proj (entries log))) {k : Nat} {e : Entry Msg}
    (stood : StoodFrom (WaitsClosed c.agreed) (entries log) (k + 1)) (from_ : (entries log)[k]? = some e) :
    (w.val = 0 ∨ ∃ due : Nat, w.val ≤ due ∧ due ≤ s.clock.val + 60000 ∧
      (EchoHoldsUntil tcpEndpointConfig.rto c.agreed (entries log) due ∨
        (due : Rat) ≤ e.time + wholeRto tcpEndpointConfig.rto c.agreed (entries log))) ∨ PutOff mem s nm := by
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨member, rfl⟩ := open_now reads named now_
  have host := inv.toRel
  obtain ⟨own, reads₀, rows, notBefore, due⟩ := inv.witness
  obtain ⟨i, row, inc, active, rfl, four, waits, ⟨j, shut, there⟩, whole, held⟩ :=
    TcpLayerLate.row_of_closed_wait host reads₀ rows.rows reads named member live first took stood from_
  by_cases putOff : RowPutOff s row
  · exact .inr ⟨putOff.2, i, row, active.1, rfl, active.2.1, putOff.1⟩
  left
  obtain ⟨timers, now⟩ := (wake_row rows.rows host.host_queue active.1 active.2.1 run).1 putOff
  rw [notBefore.timers_wake_eq i row active.1] at timers
  have clock := host.clock_inv.row_now_le i row active.1
  have clause := due.window_waits i row inc active
  rcases clause.closed waits with owes | kept | soon
  · exact .inl (now (TcpLayerLate.owes_now host rows.rows active four waits.1 owes))
  · have timed : row.state ≠ .TimeWait := by
      rcases (TcpLayerLate.waits_open host rows.rows active four waits.1).2 with is | is | is | is | is | is <;>
        rw [is] <;> nofun
    obtain ⟨_, _, _, _, _, ends⟩ := (host.clock_inv.row_ecn_hold_clock i row active.1 four timed kept.1).2
    have := kept.2
    exact .inr ⟨row.ecn.hold_end.val, by omega, by omega,
      .inl (held ((rows.recovery active.1 active.2.2.1).hold_start.held ⟨four, timed⟩ kept.1))⟩
  · have wf := (rows.rows.slot_wf i row active.1).connected four
    have most := (active.2.2.2.rto_sync four).2.2
    rw [whole] at most
    have soon : row.timers.persist.val ≤ row.retrans.una_since.val + row.rtt.rto.val := by
      rwa [TcpEffect.rtoMs_val_of_bounded row wf.rto_max] at soon
    have := wf.una_since
    have := wf.rto_max
    refine .inr ⟨row.retrans.una_since.val + row.rtt.rto.val, by omega, by omega, .inr ?_⟩
    have since : (row.retrans.una_since.val : Rat) ≤ e.time := by exact_mod_cast clause.shut j e shut there
    push_cast
    linarith

theorem wake_by_probe (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.wake s = ok w) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project l))) {c : Inc Msg} {log : List (Ev Msg)}
    (now_ : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log))
    (live : ended (proj (entries log)) = false) {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    (took : TookScale option c.agreed (proj (entries log))) {k : Nat} {e : Entry Msg}
    (stood : StoodFrom (WaitsClosed c.agreed) (entries log) (k + 1)) (from_ : (entries log)[k]? = some e) {t : Nat}
    (over : (e.time : Rat) + wholeRto tcpEndpointConfig.rto c.agreed (entries log) ≤ t)
    (free : ¬ EchoHoldsUntil tcpEndpointConfig.rto c.agreed (entries log) t) : w.val ≤ t ∨ PutOff mem s nm := by
  refine (wake_or_put_off rel run reads named now_ live first took stood from_).imp_left ?_
  rintro (zero | ⟨due, by_, -, ⟨i, x, m, came, echo, ends, quiet⟩ | soon⟩)
  · omega
  · refine by_.trans (Nat.le_of_not_lt fun past => free ⟨i, x, m, came, echo, le_trans ?_ ends, quiet⟩)
    exact_mod_cast past.le
  · exact by_.trans (by exact_mod_cast soon.trans over)

/-- There is such a wake, whatever the time. -/
theorem wake_set_by_probe (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.wake s = ok w) {cs : Nat → List (Inc Msg)}
    (early : (tcpForm config key cookieKey deviceMtu).clock l 0#u64 < U64.max / 2)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project l))) {c : Inc Msg} {log : List (Ev Msg)}
    (now_ : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log))
    (live : ended (proj (entries log)) = false) {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    (took : TookScale option c.agreed (proj (entries log))) {k : Nat} {e : Entry Msg}
    (stood : StoodFrom (WaitsClosed c.agreed) (entries log) (k + 1)) (from_ : (entries log)[k]? = some e) :
    w.val ≠ U64.max ∨ PutOff mem s nm := by
  rw [clock_of_rel rel, show callTime 0#u64 = 0 from rfl, Nat.max_zero] at early
  have := U64.max_eq
  refine (wake_or_put_off rel run reads named now_ live first took stood from_).imp_left ?_
  rintro (zero | ⟨due, by_, most, -⟩) <;> omega

end TcpTop
