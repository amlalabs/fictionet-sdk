import StackProofs.Effect.Sockets.ReportsTaken
import StackProofs.Top.Glue.InsideTurns
import StackProofs.Top.Glue.PollEndWakeRound
import StackProofs.Top.Glue.PollEgressSkipped
import StackProofs.Top.Glue.PollUdpRetryClock
import StackProofs.Top.Glue.PollEntryIpAdmittedClockSpec
import StackProofs.Top.Glue.PollPublicClockContextObservationsWake
import StackProofs.Top.Glue.PollPublicReachedSettingsFrame
import StackProofs.Top.Glue.PollReturnsUnitCarried
import StackProofs.Effect.TcpQuietWake
import TcpLayer.Top.Wake.IdleUntil
import TcpLayer.Top.Wake.RestsError

/-! # TCP is at rest where the egress loop ends

`egress_loop_tcp_rests`: when no step of the loop answered Full, TCP is at rest at the clock of the stack
at the state the loop left. The loop skips TCP on its saved deadline `due_at`, so the proof carries
`TcpDueCovers`: before a saved deadline that is not over, TCP has nothing to do. Every loop keeps it
(`egress_loop_tcp_covers`). With the device full, TCP is at rest too, or its held text got its time
(`egress_loop_tcp_ends`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {now : time.Instant} {isIp udpEmpty tcpIdle : Bool}

/-- The deadline the table saved is over at `clock`, or TCP has nothing to do before it. -/
def TcpDueCovers (p : PublicProfile) (table : p.TcpTable) (clock : U64) : Prop :=
  table.due_at.val ≤ clock.val ∨
    TcpTop.IdleUntil p.tcp.fictionet_layer_tcpmemoryMemoryInst table.host table.due_at

/-- What a poll writes to the table outside its loop keeps the deadline: it marks the table due, or gives the
host no work. -/
theorem tcp_due_covers_frame (clock : U64) : TcpPhaseFrame p.tcp fun table => TcpDueCovers p table clock where
  same covers _ host due := by unfold TcpDueCovers at *; rw [host, due]; exact covers
  clocked _ _ covers :=
    covers.imp_right fun idle => idle.frame (rows := fun _ row slot => .inr ⟨row, slot, rfl, rfl, rfl⟩)
  marked _ _ due := .inl (by rw [due]; exact Nat.zero_le _)
  learned covers run := by
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact covers.imp_right fun idle => idle.frame (rows := fun _ row slot => .inr ⟨row, slot, rfl, rfl, rfl⟩)
  failed covers run := covers.imp_right fun idle => idle.failed_v6 p.storage.tcpLayer run
  reports {a _ _ _} run covers := by
    have taken := StackEffect.tcpSockets_pull_reports_taken run
    have due := (StackEffect.reports_taken_keep (I := fun _ => True) (fun _ _ => trivial) taken trivial).2.1
    unfold TcpDueCovers at *
    rw [due]
    exact covers.imp_right fun idle => (StackEffect.reports_taken_keep (I := (TcpTop.IdleUntil _ · a.due_at))
      (fun idle pull => idle.pull p.storage.tcpLayer pull) taken idle).1

/-- TCP is at rest at `clock`, the time its table has, or later. -/
def TcpAtRest (p : PublicProfile) (table : p.TcpTable) (clock : U64) : Prop :=
  table.now = clock ∧ ∃ t, clock.val ≤ t ∧ TcpTop.RestsAt p.tcp.fictionet_layer_tcpmemoryMemoryInst table.host t

theorem TcpDueCovers.at_rest {table : p.TcpTable} {clock : U64} (covers : TcpDueCovers p table clock)
    (time : table.now = clock) (early : clock.val < table.due_at.val) : TcpAtRest p table clock :=
  ⟨time, clock.val, le_rfl, (covers.resolve_left (Nat.not_le.mpr early)).rests early⟩

/-- TCP's relation at a state whose host has the MTU of the device. -/
theorem PublicPollAt.tcp_rel {state : p.State} {m : PublicModel p} (at_ : PublicPollAt p state m)
    (synced : PublicSynced p state m) :
    TcpTop.TcpRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer m.base.tcpCfg m.base.tcpKey
      m.base.cookieKey m.base.mtu state.sockets.tcp.host m.tcpLog m.tcpEvents := by
  have rel := at_.tcp
  unfold PublicTcpReached at rel
  rw [← synced.1] at rel ⊢
  exact rel.1

/-- A step of TCP that found nothing: `prepare` offered no segment. -/
private theorem tcp_step_nothing {a b : p.State}
    (step : iface.egress.InterfaceOf.tcp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp a.ifaceState now a.dev a.sockets =
      ok (.Nothing, b.toTuple)) :
    b.ifaceState.stack = a.ifaceState.stack ∧
      (fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
        p.tcp.fictionet_layer_tcpmemoryMemoryInst a.sockets.tcp.host a.ifaceState.stack.last_now) =
          ok (none, b.sockets.tcp.host) := by
  unfold iface.egress.InterfaceOf.tcp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨_, _, _⟩, prepares, rest⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at rest
    cases StackEffect.Tx.PrepareTcpIp.of_run prepares with
    | idle offered => cases b; cases Library.ok_inj rest; exact ⟨rfl, offered⟩
    | emit =>
      obtain ⟨⟨sent, _, _, _⟩, _, rest⟩ := Library.bind_ok_inv rest
      cases sent <;> cases Library.ok_inj rest
    | inside =>
      obtain ⟨⟨_, _, _⟩, turned, rest⟩ := Library.bind_ok_inv rest
      cases StackEffect.Iface.TurnBackTcp.of_run turned <;> cases Library.ok_inj rest
    | later | never => cases Library.ok_inj rest
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨_, _, _⟩, prepares, rest⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at rest
    cases StackEffect.Tx.PrepareTcpEth.of_run prepares with
    | idle offered => cases b; cases Library.ok_inj rest; exact ⟨rfl, offered⟩
    | emit =>
      obtain ⟨⟨sent, _, _, _⟩, _, rest⟩ := Library.bind_ok_inv rest
      cases sent <;> cases Library.ok_inj rest
    | inside =>
      obtain ⟨⟨_, _, _⟩, turned, rest⟩ := Library.bind_ok_inv rest
      cases StackEffect.Iface.TurnBackTcp.of_run turned <;> cases Library.ok_inj rest
    | later | never | refused | unresolved => cases Library.ok_inj rest

variable (laws : PublicPollStepLaws p)

include laws

omit laws in
private theorem PublicTurnState.quick_wake {a : p.State} (here : PublicTurnState p isIp a) {wake : U64}
    (run : fictionet_layer_tcp.Tcp.single_row_idle_wake p.tcp.fictionet_layer_tcpmemoryMemoryInst a.sockets.tcp.host =
      ok wake) (nonzero : wake ≠ 0#u64) :
    TcpTop.IdleUntil p.tcp.fictionet_layer_tcpmemoryMemoryInst a.sockets.tcp.host wake :=
  let ⟨_, at_, turn⟩ := here
  TcpTop.quick_wake_idle (at_.tcp_rel turn.synced) run nonzero

omit laws in
/-- A deadline that is over stays over when it is kept or set to 0. -/
private theorem still_due {due next clock later : U64} (kept : next = due ∨ next = 0#u64) (same : later = clock)
    (over : due.val ≤ clock.val) : next.val ≤ later.val := by
  subst same
  rcases kept with rfl | rfl
  · exact over
  · exact Nat.zero_le _

/-- What TCP's own turn leaves, from a table that is due. -/
private theorem tcp_run_rests {udpMay sent finalSent : Bool} {s s' : p.Iface} {dev dev' : p.D} {set set' : p.Sockets}
    {went : iface.Went}
    (run : TcpTurnRun isIp p.driver p.tcp p.udp now udpMay s dev set sent s' dev' set' finalSent went)
    (here : PublicTurnState p isIp ⟨s, dev, set⟩) (clock : set.tcp.now = s.stack.last_now)
    (due : set.tcp.due_at.val ≤ s.stack.last_now.val) :
    PublicTurnState p isIp ⟨s', dev', set'⟩ ∧ set'.tcp.now = s'.stack.last_now ∧
      TcpDueCovers p set'.tcp s'.stack.last_now ∧
      (went = .Nothing → ∃ t, s'.stack.last_now.val ≤ t ∧
        TcpTop.RestsAt p.tcp.fictionet_layer_tcpmemoryMemoryInst set'.tcp.host t) := by
  induction run with
  | @stop s s' dev dev' set set' _ went _ step =>
    obtain ⟨last, table, dueAt⟩ := tcp_step_schedule_frame step
    have there := here.tcp_step laws (after := ⟨s', dev', set'⟩) step
    refine ⟨there, by rw [table, last]; exact clock, .inl (still_due dueAt last due), fun nothing => ?_⟩
    subst nothing
    obtain ⟨m, at_, turn⟩ := here
    obtain ⟨_, quiet⟩ := tcp_step_nothing (a := ⟨s, dev, set⟩) (b := ⟨s', dev', set'⟩) step
    have early : s.stack.last_now.val < _ := at_.clock_early
    rw [last]
    exact TcpTop.prepare_none_rests (at_.tcp_rel turn.synced) quiet (by omega)
  | @sentIdle s s' dev dev' set set' _ wake step idle nonzero future =>
    obtain ⟨last, table, _⟩ := tcp_step_schedule_frame step
    have time : set'.tcp.now = s'.stack.last_now := by rw [table, last]; exact clock
    have there := here.tcp_step laws (after := ⟨s', dev', set'⟩) step
    have idle := there.quick_wake idle nonzero
    refine ⟨there.table (next := { set'.tcp with due_at := wake }) rfl, time, .inr idle,
      fun _ => ⟨_, le_rfl, idle.rests ?_⟩⟩
    rw [← time]; exact future
  | @sentYieldWake s s' dev dev' set set' _ wake step idle nonzero _ _ =>
    obtain ⟨last, table, _⟩ := tcp_step_schedule_frame step
    have there := here.tcp_step laws (after := ⟨s', dev', set'⟩) step
    exact ⟨there.table (next := { set'.tcp with due_at := wake }) rfl,
      by show set'.tcp.now = _; rw [table, last]; exact clock, .inr (there.quick_wake idle nonzero), nofun⟩
  | @sentMoreWake s mid _ dev midDev _ set midSet _ _ _ wake _ step _ _ over _ _ ih =>
    obtain ⟨last, table, _⟩ := tcp_step_schedule_frame step
    refine ih ((here.tcp_step laws (after := ⟨mid, midDev, midSet⟩) step).table
      (next := { midSet.tcp with due_at := wake }) rfl) (by show midSet.tcp.now = _; rw [last, ← clock]; exact table) ?_
    show wake.val ≤ _
    rw [last, ← clock, ← table]
    exact Nat.le_of_not_lt over
  | @sentYield s s' dev dev' set set' _ step _ _ =>
    obtain ⟨last, table, dueAt⟩ := tcp_step_schedule_frame step
    exact ⟨here.tcp_step laws (after := ⟨s', dev', set'⟩) step,
      by rw [table, last]; exact clock, .inl (still_due dueAt last due), nofun⟩
  | @sentMore s mid _ dev midDev _ set midSet _ _ _ _ step _ _ _ ih =>
    obtain ⟨last, table, dueAt⟩ := tcp_step_schedule_frame step
    exact ih (here.tcp_step laws (after := ⟨mid, midDev, midSet⟩) step)
      (by rw [last, ← clock]; exact table) (still_due dueAt last due)

omit laws in
/-- The end of TCP's turn saves TCP's wake, or 0, or leaves the deadline. The wake is read only of a host at rest. -/
private theorem egress_done_covers {before after : p.TcpTable} {active : Bool} {clock : U64} {m : PublicModel p}
    (done : sockets.tcp.TcpSockets.egress_done p.tcp before active = ok after) (covers : TcpDueCovers p before clock)
    (rel : TcpTop.TcpRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer m.base.tcpCfg m.base.tcpKey
      m.base.cookieKey m.base.mtu before.host m.tcpLog m.tcpEvents)
    (rests : active = false → ∃ t, TcpTop.RestsAt p.tcp.fictionet_layer_tcpmemoryMemoryInst before.host t) :
    TcpDueCovers p after clock ∧ after.now = before.now := by
  unfold sockets.tcp.TcpSockets.egress_done at done
  split at done
  · cases Library.ok_inj done; exact ⟨covers, rfl⟩
  · rename_i idle
    obtain ⟨wake, quiet, done⟩ := Library.bind_ok_inv done
    cases Library.ok_inj done
    refine ⟨?_, rfl⟩
    rw [StackEffect.tcp_quiet_wake_eq] at quiet
    obtain ⟨_, _, quiet⟩ := Library.bind_ok_inv quiet
    split at quiet
    · rename_i free
      obtain ⟨_, rests⟩ := rests (by cases active <;> simp_all)
      exact .inr (rests.idle_until rel free.2 quiet)
    · cases Library.ok_inj quiet
      exact .inl (Nat.zero_le _)

private theorem tcp_turn_rests {udpMay changed changed' : Bool} {s s' : p.State} {went : iface.Went}
    (run : iface.egress.InterfaceOf.tcp_turn isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets udpMay changed =
      ok (went, s'.ifaceState, s'.dev, s'.sockets, changed')) (here : PublicTurnState p isIp s)
    (clock : s.sockets.tcp.now = s.ifaceState.stack.last_now)
    (due : s.sockets.tcp.due_at.val ≤ s.ifaceState.stack.last_now.val) :
    PublicTurnState p isIp s' ∧ TcpDueCovers p s'.sockets.tcp s'.ifaceState.stack.last_now ∧
      (went = .Nothing → TcpAtRest p s'.sockets.tcp s'.ifaceState.stack.last_now) := by
  obtain ⟨set, _, table, run, done, out, _⟩ := tcp_turn_to_run run
  obtain ⟨there, time, covers, rests⟩ := tcp_run_rests laws run here clock due
  have ⟨m, at_, turn⟩ := there
  have host := (public_egress_done done).1
  obtain ⟨covers, sameTime⟩ := egress_done_covers done covers (at_.tcp_rel turn.synced) fun idle =>
    (rests (by cases went <;> simp_all [wentActive])).imp fun _ => And.right
  cases s'
  cases out
  refine ⟨there.table host, covers, fun nothing => ⟨sameTime.trans time, ?_⟩⟩
  show ∃ t, _ ∧ TcpTop.RestsAt _ table.host t
  rw [host]
  exact rests nothing

omit laws in
/-- What a part of the loop that does not ask TCP leaves of it: TCP may hear of a packet that stays inside the host, and
is then due at once, but gets nothing to do. -/
structure TcpUnasked (p : PublicProfile) (before after : p.State) : Prop where
  clock : after.ifaceState.stack.last_now = before.ifaceState.stack.last_now
  time : after.sockets.tcp.now = before.sockets.tcp.now
  due : after.sockets.tcp.due_at = before.sockets.tcp.due_at ∨ after.sockets.tcp.due_at = 0#u64
  idle : ∀ {wake}, TcpTop.IdleUntil p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host wake →
    TcpTop.IdleUntil p.tcp.fictionet_layer_tcpmemoryMemoryInst after.sockets.tcp.host wake

/-- TCP stays at rest where it was. What the layers below put off stays put off. -/
def TcpStaysAtRest (p : PublicProfile) (before after : p.State) : Prop :=
  ∀ {t}, before.ifaceState.stack.last_now.val ≤ t → TcpTop.RestsAt p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host
      t →
    TcpTop.RestsAt p.tcp.fictionet_layer_tcpmemoryMemoryInst after.sockets.tcp.host t

omit laws in
theorem TcpUnasked.same {before after : p.State} (clock : after.ifaceState.stack.last_now = before.ifaceState.stack.last_now)
    (table : after.sockets.tcp = before.sockets.tcp) : TcpUnasked p before after :=
  ⟨clock, by rw [table], .inl (by rw [table]), by rw [table]; exact id⟩

omit laws in
theorem TcpUnasked.covers {before after : p.State} (left : TcpUnasked p before after)
    (covers : TcpDueCovers p before.sockets.tcp before.ifaceState.stack.last_now) :
    TcpDueCovers p after.sockets.tcp after.ifaceState.stack.last_now := by
  unfold TcpDueCovers
  rw [left.clock]
  rcases left.due with same | zero
  · rw [same]; exact covers.imp_right left.idle
  · exact .inl (by rw [zero]; exact Nat.zero_le _)

omit laws in
theorem TcpUnasked.at_rest {before after : p.State} (left : TcpUnasked p before after) (stays : TcpStaysAtRest p before after)
    (rests : TcpAtRest p before.sockets.tcp before.ifaceState.stack.last_now) :
    TcpAtRest p after.sockets.tcp after.ifaceState.stack.last_now := by
  unfold TcpAtRest
  rw [left.clock, left.time]
  exact ⟨rests.1, rests.2.imp fun _ ⟨by_, rests⟩ => ⟨by_, stays by_ rests⟩⟩

omit laws in
theorem TcpUnasked.trans {a b c : p.State} (first : TcpUnasked p a b) (next : TcpUnasked p b c) : TcpUnasked p a c where
  clock := next.clock.trans first.clock
  time := next.time.trans first.time
  due := next.due.elim (fun same => same ▸ first.due) .inr
  idle := next.idle ∘ first.idle

/-- What IP owes the host itself is settled: TCP hears of no segment. -/
theorem PublicLoopState.settles_unasked {s settled : p.State} (here : PublicLoopState p isIp s)
    (settles : PhaseSettles p.tcp p.udp s settled) : TcpUnasked p s settled := by
  obtain ⟨m, at_, synced, -⟩ := here
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hears, -⟩ := laws.inside settles m at_ synced
  obtain ⟨call⟩ := settles
  have settles := StackEffect.Tx.SettlesInside.of_due call
  exact ⟨congrArg (·.last_now) settles.beside, settles.heard.tcp_clock.1, settles.heard.tcp_clock.2,
    hears.tcp_idle p.storage.tcpLayer⟩

private theorem PublicTurnState.udp_step_unasked {s after : p.State} {went : iface.Went} (here : PublicTurnState p isIp s)
    (step : iface.egress.InterfaceOf.udp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets =
      ok (went, after.toTuple)) : TcpUnasked p s after ∧ TcpStaysAtRest p s after := by
  obtain ⟨_, heard⟩ := udp_step_sockets step
  obtain ⟨_, at_, turn⟩ := here
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, native⟩ :=
    laws.udpStep (turn.medium.trans (congrArg _ turn.ready.lowerAt.medium.symm)) step _ at_ turn.synced turn.ready
  obtain ⟨own, same, hears⟩ := native.hears rfl
  refine ⟨⟨udp_step_keeps_clock step, heard.tcp_clock.1, heard.tcp_clock.2, fun idle =>
    hears.tcp_idle p.storage.tcpLayer (by rw [same]; exact idle)⟩, fun {t} by_ rests => ?_⟩
  exact (hears.keeps (Kept := fun host => TcpTop.RestsAt _ host t ∧ TcpTop.ResetsTracked _ host)
      (fun no => (no turn.ready.settled).elim)
    (fun kept quiet run => kept.1.hears_error p.storage.tcpLayer kept.2 quiet ((Nat.min_le_left ..).trans by_) run)
    (fun kept run => kept.1.learned kept.2 run) (by rw [same]; exact ⟨rests, TcpTop.resets_tracked (at_.tcp_rel turn.synced)⟩)).1

private theorem PublicTurnState.udp_turn_unasked {due changed changed' : Bool} {s s' : p.State} {went : iface.Went}
    (here : PublicTurnState p isIp s)
    (run : iface.egress.InterfaceOf.udp_turn isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets due changed =
      ok (went, s'.ifaceState, s'.dev, s'.sockets, changed')) : PublicTurnState p isIp s' ∧ TcpUnasked p s s' ∧ TcpStaysAtRest p s s' := by
  have runs {s s' : p.Iface} {dev dev' : p.D} {set set' : p.Sockets} {sent finalSent : Bool} {w : iface.Went}
      (steps : UdpTurnRun isIp p.driver p.tcp p.udp now due s dev set sent s' dev' set' finalSent w)
      (here : PublicTurnState p isIp ⟨s, dev, set⟩) :
      PublicTurnState p isIp ⟨s', dev', set'⟩ ∧ TcpUnasked p ⟨s, dev, set⟩ ⟨s', dev', set'⟩ ∧
        TcpStaysAtRest p ⟨s, dev, set⟩ ⟨s', dev', set'⟩ := by
    induction steps with
    | @stop s s' dev dev' set set' _ _ _ step | @sentYield s s' dev dev' set set' _ step _ =>
      exact ⟨here.udp_step laws (after := ⟨s', dev', set'⟩) step, here.udp_step_unasked laws (after := ⟨s', dev', set'⟩) step⟩
    | @sentMore s mid _ dev midDev _ set midSet _ _ _ _ step _ _ ih =>
      obtain ⟨there, next, still⟩ := ih (here.udp_step laws (after := ⟨mid, midDev, midSet⟩) step)
      obtain ⟨first, stays⟩ := here.udp_step_unasked laws (after := ⟨mid, midDev, midSet⟩) step
      exact ⟨there, first.trans next, fun by_ rests => still (first.clock ▸ by_) (stays by_ rests)⟩
  obtain ⟨_, steps, _⟩ := udp_turn_to_run run
  exact runs steps here

/-- A turn of the transports, for TCP: one that did not ask TCP leaves its table, and one that did, on a table
that was due, leaves a deadline until which TCP is at rest; when it answered Nothing TCP is at rest. -/
theorem turn_tcp_rests {s after : p.State} {due waits before marked : Bool} {went : iface.Went}
    (here : PublicTurnState p isIp s) (clock : s.sockets.tcp.now = s.ifaceState.stack.last_now)
    (over : due = true → s.sockets.tcp.due_at.val ≤ s.ifaceState.stack.last_now.val)
    (run : iface.egress.InterfaceOf.turn isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets (due, waits) before =
      ok (went, after.ifaceState, after.dev, after.sockets, marked)) :
    (due = false → TcpUnasked p s after ∧ TcpStaysAtRest p s after) ∧
      (due = true → TcpDueCovers p after.sockets.tcp after.ifaceState.stack.last_now ∧
        (went = .Nothing → TcpAtRest p after.sockets.tcp after.ifaceState.stack.last_now)) := by
  cases due with
  | false =>
    rw [turn_tcp_skipped_eq s waits before] at run
    refine ⟨fun _ => ?_, nofun⟩
    cases waits with
    | false => cases after; cases Library.ok_inj run; exact ⟨.same rfl rfl, fun _ => id⟩
    | true => exact (here.udp_turn_unasked laws run).2
  | true =>
    refine ⟨nofun, fun _ => ?_⟩
    have due := over rfl
    cases first : s.ifaceState.stack.turn with
    | First =>
      rw [turn_tcp_first_eq _ _ _ _ _ _ _ _ _ _ _ first] at run
      obtain ⟨⟨one, i, d, set, c⟩, ran, rest⟩ := Library.bind_ok_inv run
      obtain ⟨there, half⟩ := tcp_turn_rests laws (s' := ⟨i, d, set⟩) ran here clock due
      cases one with
      | Sent | Retry | Full => cases after; cases Library.ok_inj rest; exact half
      | Nothing =>
        cases waits with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at rest
          cases after; cases Library.ok_inj rest; exact half
        | true =>
          simp only [↓reduceIte] at rest
          obtain ⟨-, left, stays⟩ := there.udp_turn_unasked laws rest
          exact ⟨left.covers half.1, fun _ => left.at_rest stays (half.2 rfl)⟩
    | Second =>
      rw [turn_udp_first_eq _ _ _ _ _ _ _ _ _ _ _ first] at run
      obtain ⟨⟨one, i, d, set, c⟩, ran, rest⟩ := Library.bind_ok_inv run
      have ⟨ready, left⟩ : PublicTurnState p isIp ⟨i, d, set⟩ ∧ TcpUnasked p s ⟨i, d, set⟩ := by
        cases waits with
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at ran; cases Library.ok_inj ran; exact ⟨here, .same rfl rfl⟩
        | true =>
          simp only [↓reduceIte] at ran
          exact (here.udp_turn_unasked laws (s' := ⟨i, d, set⟩) ran).imp_right And.left
      cases one with
      | Sent | Retry | Full => cases after; cases Library.ok_inj rest; exact ⟨left.covers (.inl due), nofun⟩
      | Nothing =>
        simp only [↓reduceIte] at rest
        exact (tcp_turn_rests laws (s := ⟨i, d, set⟩) (s' := after) rest ready
          (left.time.trans (clock.trans left.clock.symm)) (still_due left.due left.clock due)).2

/-- What the loop carries of TCP: the saved deadline covers its wake, and where the loop leaves TCP out it has nothing to
do now. -/
structure TcpInLoop (p : PublicProfile) (tcpIdle : Bool) (state : p.State) : Prop where
  covers : TcpDueCovers p state.sockets.tcp state.ifaceState.stack.last_now
  idle : tcpIdle = true → ∃ wake : U64, state.ifaceState.stack.last_now.val < wake.val ∧
    TcpTop.IdleUntil p.tcp.fictionet_layer_tcpmemoryMemoryInst state.sockets.tcp.host wake

omit laws in
theorem TcpUnasked.in_loop {before after : p.State} (left : TcpUnasked p before after) (here : TcpInLoop p tcpIdle before) :
    TcpInLoop p tcpIdle after :=
  ⟨left.covers here.covers, fun idle => (here.idle idle).imp fun _ => .imp (left.clock ▸ ·) left.idle⟩

omit laws in
/-- What a round read of TCP: whether its deadline is over, unless the loop leaves TCP out. -/
private theorem round_reads_tcp {s : p.State} {set : p.Sockets} {due waits : Bool}
    (reads : egressRoundReads udpEmpty tcpIdle p.tcp p.udp s = ok (due, waits, set)) :
    set.tcp = { s.sockets.tcp with now := s.ifaceState.stack.last_now } ∧
      (due = true → tcpIdle = false ∧ s.sockets.tcp.due_at.val ≤ s.ifaceState.stack.last_now.val) ∧
      (due = false → tcpIdle = false → s.ifaceState.stack.last_now.val < s.sockets.tcp.due_at.val) := by
  unfold egressRoundReads at reads
  obtain ⟨tick, clock, reads⟩ := Library.bind_ok_inv reads
  obtain rfl := Library.ok_inj clock
  obtain ⟨asked, read, reads⟩ := Library.bind_ok_inv reads
  obtain ⟨⟨_, _⟩, _, reads⟩ := Library.bind_ok_inv reads
  simp only [Std.uncurry_apply_pair] at reads
  cases Library.ok_inj reads
  refine ⟨rfl, ?_⟩
  cases tcpIdle with
  | true => simp only [↓reduceIte] at read; cases Library.ok_inj read; exact ⟨nofun, fun _ => nofun⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at read
    unfold sockets.tcp.TcpSockets.egress_due at read
    have := Library.ok_inj read
    subst this
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, true_and, forall_const]
    exact ⟨fun h => h, fun h => Nat.lt_of_not_le h⟩

omit laws in
private theorem pull_tcp {s : p.State} {set : p.Sockets} (here : TcpInLoop p tcpIdle s)
    (pulled : udpPulled p.udp s = ok set) : TcpInLoop p tcpIdle (s.withSockets set) := by
  obtain ⟨_, _, _, _, _, rfl⟩ := udpPulled_ran pulled
  exact ⟨here.covers, here.idle⟩

omit laws in
private theorem lower_tcp {s : p.State} {stack : stackOn! p.link p.ip} {dev : p.D} (here : TcpInLoop p tcpIdle s)
    (clock : stack.last_now = s.ifaceState.stack.last_now) :
    TcpInLoop p tcpIdle ⟨{ s.ifaceState with stack }, dev, s.sockets⟩ :=
  ⟨by show TcpDueCovers p _ stack.last_now; rw [clock]; exact here.covers,
    fun idle => by rw [clock]; exact here.idle idle⟩

private theorem tcp_loop_kept :
    LoopKept p isIp udpEmpty tcpIdle now (TcpInLoop p tcpIdle) (TcpInLoop p tcpIdle) where
  lower := fun {s dev _ set _ _} _ here step =>
    lower_tcp (s := ⟨s, dev, set⟩) here (lower_step_keeps_last_now step)
  drained := fun _ here drain => lower_tcp here
    (lower_drain_keeps_last_now drain)
  pull := pull_tcp
  pullTurn := pull_tcp
  quiet := fun {s set _ _} here reads => by
    obtain ⟨tcp, _⟩ := round_reads_tcp reads
    exact ⟨by show TcpDueCovers p set.tcp _; rw [tcp]; exact here.covers,
      fun idle => by rw [tcp]; exact here.idle idle⟩
  turn := fun {s after set due _ _ _ _} public_ here reads turn => by
    obtain ⟨tcp, over, _⟩ := round_reads_tcp reads
    obtain ⟨left, asked⟩ := turn_tcp_rests laws (s := { s with sockets := set }) public_ (by
      show set.tcp.now = _; rw [tcp]) (fun yes => by show set.tcp.due_at.val ≤ _; rw [tcp]; exact (over yes).2) turn
    have kept : TcpInLoop p tcpIdle after := by
      cases due with
      | true =>
        exact ⟨(asked rfl).1, fun idle => by rw [(over rfl).1] at idle; cases idle⟩
      | false =>
        exact (left rfl).1.in_loop ⟨by rw [tcp]; exact here.covers, fun idle => by rw [tcp]; exact here.idle idle⟩
    exact ⟨kept, fun _ => kept⟩
  inside := fun public_ here settles => (public_.settles_unasked laws settles).in_loop here

omit laws in
/-- What a phase does last: TCP told that it may send is due, and so it is where its two calls ran. -/
private theorem settle_tcp {s out : p.State} {ended : EgressEnd} {marked : Bool} {answer : Bool × Bool}
    (here : TcpInLoop p tcpIdle s) (run : ended.settle p.tcp p.udp s marked = ok (answer, out)) :
    TcpInLoop p false out := by
  refine ⟨?_, nofun⟩
  obtain ⟨turn, -⟩ | ⟨-, _, _, _, -, over, -, -, rfl⟩ := EgressEnd.settle_ran run
  · cases turn with
    | turn => exact here.covers
    | told _ _ above =>
      obtain ⟨_, _, _, _, rfl⟩ := StackEffect.socket_unblocked_ran above
      exact .inl (by change (0#u64 : U64).val ≤ _; simp)
  · exact .inl over

/-- What the loop carries of TCP. -/
theorem tcp_loop_carries : LoopCarries p isIp now (TcpInLoop p) (TcpInLoop p) where
  phase := fun _ _ => tcp_loop_kept laws
  ended := fun _ => settle_tcp
  again := fun ⟨_, at_, _⟩ carried pulled => by
    refine ⟨?_, nofun⟩
    rw [(pull_phase_keeps_ready p.tcp p.udp pulled at_.lower.ready).2.1]
    exact (tcp_due_covers_frame _).pull_phase pulled carried.covers

omit laws in
/-- Where the round read that TCP is not due, TCP is at rest. -/
private theorem not_due_rests {s : p.State} {set : p.Sockets} {waits : Bool} (here : TcpInLoop p tcpIdle s)
    (reads : egressRoundReads udpEmpty tcpIdle p.tcp p.udp s = ok (false, waits, set)) :
    TcpAtRest p set.tcp s.ifaceState.stack.last_now := by
  obtain ⟨tcp, _, early⟩ := round_reads_tcp reads
  rw [tcp]
  cases idle : tcpIdle with
  | true =>
    obtain ⟨_, later, idle⟩ := here.idle idle
    exact ⟨rfl, _, le_rfl, idle.rests later⟩
  | false =>
    exact TcpDueCovers.at_rest (table := { s.sockets.tcp with now := s.ifaceState.stack.last_now }) here.covers rfl
      (early rfl idle)

omit laws in
/-- The loop leaves TCP out only when its deadline is not over. -/
theorem TcpDueCovers.in_loop {start : p.State}
    (covers : TcpDueCovers p start.sockets.tcp start.ifaceState.stack.last_now)
    (choice : EgressQueueChoice p.tcp start udpEmpty tcpIdle) : TcpInLoop p tcpIdle start.begun :=
  ⟨covers, fun idle => by
    subst idle
    unfold EgressQueueChoice at choice
    split at choice
    · cases choice
    · obtain ⟨tick, clock, due⟩ := choice
      obtain rfl := Library.ok_inj clock
      unfold sockets.tcp.TcpSockets.egress_due at due
      have := Library.ok_inj due
      simp only [Bool.not_true, decide_eq_false_iff_not] at this
      have early := Nat.lt_of_not_le this
      exact ⟨_, early, covers.resolve_left (Nat.not_le.mpr early)⟩⟩

/-- The saved deadline covers TCP where the loop ends too, a Full or not. -/
theorem egress_loop_tcp_covers {start out : p.State} {before changed noFull : Bool}
    (run : EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start out before changed noFull)
    (here : PublicLoopState p isIp start)
    (covers : TcpDueCovers p start.sockets.tcp start.ifaceState.stack.last_now) :
    TcpDueCovers p out.sockets.tcp out.ifaceState.stack.last_now :=
  have ⟨_, out⟩ := run.keeps laws here (tcp_loop_carries laws) fun _ => covers.in_loop
  out.covers

/-- Where the rounds stopped with nothing more to send, TCP is at rest. -/
theorem QuietRound.tcp_rests {mid : p.State}
    (ended : QuietRound p isIp udpEmpty tcpIdle now (TcpInLoop p tcpIdle) mid) :
    TcpAtRest p mid.sockets.tcp mid.ifaceState.stack.last_now := by
  obtain ⟨_, s, set, due, _, public_, carried, reads, _, ⟨idle, rfl⟩ | ⟨_, _, turn⟩⟩ := ended.cases
  · obtain rfl : due = false := by cases due <;> simp_all
    have rests := not_due_rests carried reads
    exact rests
  · obtain ⟨tcp, over, _⟩ := round_reads_tcp reads
    obtain ⟨left, asked⟩ := turn_tcp_rests laws (s := { s with sockets := set }) (after := mid)
      (public_.reads reads) (by show set.tcp.now = _; rw [tcp])
      (fun yes => by show set.tcp.due_at.val ≤ _; rw [tcp]; exact (over yes).2) turn
    cases due with
    | true => exact (asked rfl).2 rfl
    | false =>
      have quiet := not_due_rests carried reads
      exact (left rfl).1.at_rest (left rfl).2 quiet

/-- **TCP is at rest where the loop ends**, when the device refused nothing and turns inside the host are left. -/
theorem egress_loop_tcp_rests {start out : p.State} {before changed noFull : Bool}
    (run : EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start out before changed noFull)
    (none : noFull = true) (left : out.ifaceState.local_turns < iface.egress.LOCAL_TURN_LIMIT)
    (here : PublicLoopState p isIp start)
    (covers : TcpDueCovers p start.sockets.tcp start.ifaceState.stack.last_now) :
    TcpAtRest p out.sockets.tcp out.ifaceState.stack.last_now :=
  let ⟨_, _, _, _, _, ended, last⟩ := run.last_round laws none left here (tcp_loop_carries laws) fun _ => covers.in_loop
  last ▸ ended.tcp_rests laws

/-- **Where any loop ends**, TCP is at rest, or a transport had more to send: the text TCP holds back got its time, and its
timers ran. -/
theorem egress_loop_tcp_ends {start out : p.State} {before changed noFull : Bool}
    (run : EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start out before changed noFull)
    (here : PublicLoopState p isIp start)
    (covers : TcpDueCovers p start.sockets.tcp start.ifaceState.stack.last_now)
    (time : out.sockets.tcp.now = out.ifaceState.stack.last_now) :
    TcpAtRest p out.sockets.tcp out.ifaceState.stack.last_now ∨ ∃ (s : p.State) (held : _),
      PublicLoopState p isIp s ∧
      fictionet_layer_tcp.Tcp.held_text_waits p.tcp.fictionet_layer_tcpmemoryMemoryInst s.sockets.tcp.host
        out.ifaceState.stack.last_now = ok held ∧
      fictionet_layer_tcp.Tcp.run_timers p.tcp.fictionet_layer_tcpmemoryMemoryInst held
        out.ifaceState.stack.last_now = ok out.sockets.tcp.host := by
  obtain ⟨_, _, ⟨_, ended, rfl⟩ | ⟨_, _, _, _, public_, carried, settled, held⟩⟩ :=
    run.ends laws here (tcp_loop_carries laws) fun _ => covers.in_loop
  · exact .inl (ended.tcp_rests laws)
  · obtain ⟨-, early⟩ | ⟨-, mid, _, _, turn, -, waits, timers, rfl⟩ := EgressEnd.settle_ran settled
    · exact .inl ((settle_tcp carried settled).covers.at_rest time (early ⟨rfl, held.imp And.left And.left⟩))
    · obtain ⟨m, at_, synced, medium⟩ := public_
      obtain ⟨next, _, follows, _, _, _, _, _, _, _, _, there, synced, _⟩ := laws.lookups turn m at_ synced
      exact .inr ⟨mid, _, ⟨next, there, synced, by rw [follows.base]; exact medium⟩, waits, timers⟩

end StackGlue.Poll
