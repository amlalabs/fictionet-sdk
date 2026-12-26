import StackProofs.Effect.Sockets.ReportsTaken
import StackProofs.Top.Glue.PollEndWakeRound
import StackProofs.Top.Glue.PollEgressSkipped
import StackProofs.Top.Glue.PollUdpRetryClock
import StackProofs.Top.Glue.PollEntryIpAdmittedClockSpec
import StackProofs.Top.Glue.PollPublicClockContextObservationsWake
import StackProofs.Top.Glue.PollPublicReachedSettingsFrame
import StackProofs.Effect.TcpQuietWake
import TcpLayer.Top.Wake.IdleUntil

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
    (step : iface.egress.InterfaceOf.tcp_step isIp p.driver p.tcp p.udp a.ifaceState now a.dev a.sockets =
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
    | later | never | refused | unresolved => cases Library.ok_inj rest

variable (laws : PublicPollStepLaws p)

include laws

private theorem tcp_step_state {a b : p.State} {went : iface.Went} (here : PublicTurnState p isIp a)
    (step : iface.egress.InterfaceOf.tcp_step isIp p.driver p.tcp p.udp a.ifaceState now a.dev a.sockets =
      ok (went, b.toTuple)) : PublicTurnState p isIp b := by
  obtain ⟨m, at_, turn⟩ := here
  obtain ⟨next, _, follows, _, _, _, _, _, _, _, _, there, ⟨synced, ready⟩, _⟩ :=
    laws.tcpStep (turn.medium.trans (by rw [at_.lower.medium])) step m at_ turn.synced turn.ready
  exact ⟨next, there, synced, ready, by rw [follows.base]; exact turn.medium⟩

omit laws in
/-- The table around TCP may change. -/
private theorem PublicTurnState.facade {a : p.State} (here : PublicTurnState p isIp a) {next : p.TcpTable}
    (host : next.host = a.sockets.tcp.host) : PublicTurnState p isIp (a.withTcp next) := by
  obtain ⟨m, at_, turn⟩ := here
  exact ⟨m, at_.tcpFacade host, turn.synced.withTcp (congrArg (·.device_mtu) host), turn.ready, turn.medium⟩

omit laws in
private theorem PublicTurnState.quick_wake {a : p.State} (here : PublicTurnState p isIp a) {wake : U64}
    (run : fictionet_layer_tcp.Tcp.single_row_idle_wake p.tcp.fictionet_layer_tcpmemoryMemoryInst a.sockets.tcp.host =
      ok wake) (nonzero : wake ≠ 0#u64) :
    TcpTop.IdleUntil p.tcp.fictionet_layer_tcpmemoryMemoryInst a.sockets.tcp.host wake :=
  let ⟨_, at_, turn⟩ := here
  TcpTop.quick_wake_idle (at_.tcp_rel turn.synced) run nonzero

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
    obtain ⟨⟨_, last⟩, table, dueAt⟩ := tcp_step_schedule_frame isIp p.driver p.tcp p.udp step
    have there := tcp_step_state laws (a := ⟨s, dev, set⟩) (b := ⟨s', dev', set'⟩) here step
    refine ⟨there, by rw [table, last]; exact clock, .inl (by rw [dueAt, last]; exact due), fun nothing => ?_⟩
    subst nothing
    obtain ⟨m, at_, turn⟩ := here
    obtain ⟨_, quiet⟩ := tcp_step_nothing (a := ⟨s, dev, set⟩) (b := ⟨s', dev', set'⟩) step
    have early : s.stack.last_now.val < _ := at_.clock_early
    rw [last]
    exact TcpTop.prepare_none_rests (at_.tcp_rel turn.synced) quiet (by omega)
  | @sentIdle s s' dev dev' set set' _ wake step idle nonzero future =>
    obtain ⟨⟨_, last⟩, table, _⟩ := tcp_step_schedule_frame isIp p.driver p.tcp p.udp step
    have time : set'.tcp.now = s'.stack.last_now := by rw [table, last]; exact clock
    have there := tcp_step_state laws (a := ⟨s, dev, set⟩) (b := ⟨s', dev', set'⟩) here step
    have idle := there.quick_wake idle nonzero
    refine ⟨there.facade (next := { set'.tcp with due_at := wake }) rfl, time, .inr idle,
      fun _ => ⟨_, le_rfl, idle.rests ?_⟩⟩
    rw [← time]; exact future
  | @sentYieldWake s s' dev dev' set set' _ wake step idle nonzero _ _ =>
    obtain ⟨⟨_, last⟩, table, _⟩ := tcp_step_schedule_frame isIp p.driver p.tcp p.udp step
    have there := tcp_step_state laws (a := ⟨s, dev, set⟩) (b := ⟨s', dev', set'⟩) here step
    exact ⟨there.facade (next := { set'.tcp with due_at := wake }) rfl,
      by show set'.tcp.now = _; rw [table, last]; exact clock, .inr (there.quick_wake idle nonzero), nofun⟩
  | @sentMoreWake s mid _ dev midDev _ set midSet _ _ _ wake _ step _ _ over _ _ ih =>
    obtain ⟨⟨_, last⟩, table, _⟩ := tcp_step_schedule_frame isIp p.driver p.tcp p.udp step
    refine ih ((tcp_step_state laws (a := ⟨s, dev, set⟩) (b := ⟨mid, midDev, midSet⟩) here step).facade
      (next := { midSet.tcp with due_at := wake }) rfl) (by show midSet.tcp.now = _; rw [last, ← clock]; exact table) ?_
    show wake.val ≤ _
    rw [last, ← clock, ← table]
    exact Nat.le_of_not_lt over
  | @sentYield s s' dev dev' set set' _ step _ _ =>
    obtain ⟨⟨_, last⟩, table, dueAt⟩ := tcp_step_schedule_frame isIp p.driver p.tcp p.udp step
    exact ⟨tcp_step_state laws (a := ⟨s, dev, set⟩) (b := ⟨s', dev', set'⟩) here step,
      by rw [table, last]; exact clock, .inl (by rw [dueAt, last]; exact due), nofun⟩
  | @sentMore s mid _ dev midDev _ set midSet _ _ _ _ step _ _ _ ih =>
    obtain ⟨⟨_, last⟩, table, dueAt⟩ := tcp_step_schedule_frame isIp p.driver p.tcp p.udp step
    exact ih (tcp_step_state laws (a := ⟨s, dev, set⟩) (b := ⟨mid, midDev, midSet⟩) here step)
      (by rw [last, ← clock]; exact table) (by rw [dueAt, last]; exact due)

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
    (run : iface.egress.InterfaceOf.tcp_turn isIp p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets udpMay changed =
      ok (went, s'.ifaceState, s'.dev, s'.sockets, changed')) (here : PublicTurnState p isIp s)
    (clock : s.sockets.tcp.now = s.ifaceState.stack.last_now)
    (due : s.sockets.tcp.due_at.val ≤ s.ifaceState.stack.last_now.val) :
    TcpDueCovers p s'.sockets.tcp s'.ifaceState.stack.last_now ∧
      (went = .Nothing → TcpAtRest p s'.sockets.tcp s'.ifaceState.stack.last_now) := by
  obtain ⟨set, _, table, run, done, out, _⟩ := tcp_turn_to_run run
  obtain ⟨⟨m, at_, turn⟩, time, covers, rests⟩ := tcp_run_rests laws run here clock due
  have host := (public_egress_done done).1
  obtain ⟨covers, sameTime⟩ := egress_done_covers done covers (at_.tcp_rel turn.synced) fun idle =>
    (rests (by cases went <;> simp_all [wentActive])).imp fun _ => And.right
  cases s'
  cases out
  refine ⟨covers, fun nothing => ⟨sameTime.trans time, ?_⟩⟩
  show ∃ t, _ ∧ TcpTop.RestsAt _ table.host t
  rw [host]
  exact rests nothing

omit laws in
private theorem udp_turn_frame {due changed changed' : Bool} {s s' : p.State} {went : iface.Went}
    (run : iface.egress.InterfaceOf.udp_turn isIp p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets due changed =
      ok (went, s'.ifaceState, s'.dev, s'.sockets, changed')) :
    s'.sockets.tcp = s.sockets.tcp ∧ s'.ifaceState.stack.last_now = s.ifaceState.stack.last_now := by
  refine ⟨udp_turn_keeps_tcp isIp p.driver p.tcp p.udp run, ?_⟩
  have runs {s s' : p.Iface} {dev dev' : p.D} {set set' : p.Sockets} {sent finalSent : Bool} {w : iface.Went}
      (steps : UdpTurnRun isIp p.driver p.tcp p.udp now due s dev set sent s' dev' set' finalSent w) :
      s'.stack.last_now = s.stack.last_now := by
    induction steps with
    | stop _ step | sentYield step _ => exact udp_step_keeps_clock step
    | sentMore step _ _ ih => exact ih.trans (udp_step_keeps_clock step)
  obtain ⟨_, steps, _⟩ := udp_turn_to_run run
  exact runs steps

private theorem udp_turn_state {due changed changed' : Bool} {s s' : p.State} {went : iface.Went}
    (run : iface.egress.InterfaceOf.udp_turn isIp p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets due changed =
      ok (went, s'.ifaceState, s'.dev, s'.sockets, changed')) (here : PublicTurnState p isIp s) :
    PublicTurnState p isIp s' := by
  have one {a b : p.State} {w : iface.Went} (here : PublicTurnState p isIp a)
      (step : iface.egress.InterfaceOf.udp_step isIp p.driver p.tcp p.udp a.ifaceState now a.dev a.sockets =
        ok (w, b.toTuple)) : PublicTurnState p isIp b := by
    obtain ⟨m, at_, turn⟩ := here
    obtain ⟨next, _, follows, _, _, _, _, _, _, _, _, there, ⟨synced, ready⟩, _⟩ :=
      laws.udpStep (turn.medium.trans (by rw [at_.lower.medium])) step m at_ turn.synced turn.ready
    exact ⟨next, there, synced, ready, by rw [follows.base]; exact turn.medium⟩
  have runs {s s' : p.Iface} {dev dev' : p.D} {set set' : p.Sockets} {sent finalSent : Bool} {w : iface.Went}
      (steps : UdpTurnRun isIp p.driver p.tcp p.udp now due s dev set sent s' dev' set' finalSent w)
      (here : PublicTurnState p isIp ⟨s, dev, set⟩) : PublicTurnState p isIp ⟨s', dev', set'⟩ := by
    induction steps with
    | @stop s s' dev dev' set set' _ _ _ step | @sentYield s s' dev dev' set set' _ step _ =>
      exact one (a := ⟨s, dev, set⟩) (b := ⟨s', dev', set'⟩) here step
    | @sentMore s mid _ dev midDev _ set midSet _ _ _ _ step _ _ ih =>
      exact ih (one (a := ⟨s, dev, set⟩) (b := ⟨mid, midDev, midSet⟩) here step)
  obtain ⟨_, steps, _⟩ := udp_turn_to_run run
  exact runs steps here

/-- A turn of the transports, for TCP: one that did not ask TCP leaves its table, and one that did, on a table
that was due, leaves a deadline until which TCP is at rest; when it answered Nothing TCP is at rest. -/
theorem turn_tcp_rests {s after : p.State} {due waits before marked : Bool} {went : iface.Went}
    (here : PublicTurnState p isIp s) (clock : s.sockets.tcp.now = s.ifaceState.stack.last_now)
    (over : due = true → s.sockets.tcp.due_at.val ≤ s.ifaceState.stack.last_now.val)
    (run : iface.egress.InterfaceOf.turn isIp p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets (due, waits) before =
      ok (went, after.ifaceState, after.dev, after.sockets, marked)) :
    after.ifaceState.stack.last_now = s.ifaceState.stack.last_now ∧
      (due = false → after.sockets.tcp = s.sockets.tcp) ∧
      (due = true → TcpDueCovers p after.sockets.tcp after.ifaceState.stack.last_now ∧
        (went = .Nothing → TcpAtRest p after.sockets.tcp after.ifaceState.stack.last_now)) := by
  have udpKeeps {a b : p.State} {d x y : Bool} {w : iface.Went}
      (run : iface.egress.InterfaceOf.udp_turn isIp p.driver p.tcp p.udp a.ifaceState now a.dev a.sockets d x =
        ok (w, b.ifaceState, b.dev, b.sockets, y)) := udp_turn_frame run
  cases due with
  | false =>
    rw [turn_tcp_skipped_eq s waits before] at run
    refine ⟨?_, fun _ => ?_, nofun⟩ <;> cases waits
    · cases after; cases Library.ok_inj run; rfl
    · exact (udpKeeps run).2
    · cases after; cases Library.ok_inj run; rfl
    · exact (udpKeeps run).1
  | true =>
    refine (fun whole => ⟨whole.1, nofun, fun _ => whole.2⟩ : _ ∧ _ → _) ?_
    have due := over rfl
    cases first : s.ifaceState.stack.turn with
    | First =>
      rw [turn_tcp_first_eq _ _ _ _ _ _ _ _ _ _ _ first] at run
      obtain ⟨⟨one, i, d, set, c⟩, ran, rest⟩ := Library.bind_ok_inv run
      have last := (tcp_turn_keeps_udp isIp p.driver p.tcp p.udp ran).2
      have half := tcp_turn_rests laws (s' := ⟨i, d, set⟩) ran here clock due
      cases one with
      | Sent | Retry | Full => cases after; cases Library.ok_inj rest; exact ⟨last, half⟩
      | Nothing =>
        cases waits with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at rest
          cases after; cases Library.ok_inj rest; exact ⟨last, half⟩
        | true =>
          simp only [↓reduceIte] at rest
          obtain ⟨same, stays⟩ := udpKeeps (a := ⟨i, d, set⟩) (b := after) rest
          refine ⟨stays.trans last, ?_, fun _ => ?_⟩ <;> rw [same, stays]
          · exact half.1
          · exact half.2 rfl
    | Second =>
      rw [turn_udp_first_eq _ _ _ _ _ _ _ _ _ _ _ first] at run
      obtain ⟨⟨one, i, d, set, c⟩, ran, rest⟩ := Library.bind_ok_inv run
      have kept : set.tcp = s.sockets.tcp ∧ i.stack.last_now = s.ifaceState.stack.last_now := by
        cases waits with
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at ran; cases Library.ok_inj ran; exact ⟨rfl, rfl⟩
        | true => simp only [↓reduceIte] at ran; exact udpKeeps (b := ⟨i, d, set⟩) ran
      cases one with
      | Sent | Retry | Full =>
        cases after; cases Library.ok_inj rest
        exact ⟨kept.2, .inl (by rw [kept.1, kept.2]; exact due), nofun⟩
      | Nothing =>
        simp only [↓reduceIte] at rest
        have ready : PublicTurnState p isIp ⟨i, d, set⟩ := by
          cases waits with
          | false => simp only [Bool.false_eq_true, ↓reduceIte] at ran; cases Library.ok_inj ran; exact here
          | true =>
            simp only [↓reduceIte] at ran
            exact udp_turn_state laws (s' := ⟨i, d, set⟩) ran here
        obtain ⟨covers, later⟩ := tcp_turn_rests laws (s := ⟨i, d, set⟩) (s' := after) rest ready
          (by rw [kept.1, kept.2]; exact clock) (by rw [kept.1, kept.2]; exact due)
        exact ⟨(tcp_turn_keeps_udp isIp p.driver p.tcp p.udp rest).2.trans kept.2, covers, later⟩

/-- What the loop carries of TCP: the saved deadline covers its wake, and where the loop leaves TCP out the
deadline is not over. -/
structure TcpInLoop (p : PublicProfile) (tcpIdle : Bool) (state : p.State) : Prop where
  covers : TcpDueCovers p state.sockets.tcp state.ifaceState.stack.last_now
  idle : tcpIdle = true → state.ifaceState.stack.last_now.val < state.sockets.tcp.due_at.val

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
private theorem lower_tcp {s : p.State} {stack : Stack p.R p.MB} {dev : p.D} (here : TcpInLoop p tcpIdle s)
    (clock : stack.last_now = s.ifaceState.stack.last_now) :
    TcpInLoop p tcpIdle ⟨{ s.ifaceState with stack }, dev, s.sockets⟩ :=
  ⟨by show TcpDueCovers p _ stack.last_now; rw [clock]; exact here.covers,
    fun idle => by show stack.last_now.val < _; rw [clock]; exact here.idle idle⟩

private theorem tcp_loop_kept :
    LoopKept p isIp udpEmpty tcpIdle now (TcpInLoop p tcpIdle) (TcpInLoop p tcpIdle) where
  lower := fun {s dev _ set _ _} _ here step =>
    lower_tcp (s := ⟨s, dev, set⟩) here (lower_step_keeps_last_now p.driver now step).1
  drained := fun _ here drain => lower_tcp here
    (lower_drain_keeps_last_now_of_step (fun _ _ _ _ _ step => (lower_step_keeps_last_now p.driver now step).1) drain)
  pull := pull_tcp
  pullTurn := pull_tcp
  quiet := fun {s set _ _} here reads => by
    obtain ⟨tcp, _⟩ := round_reads_tcp reads
    exact ⟨by show TcpDueCovers p set.tcp _; rw [tcp]; exact here.covers,
      fun idle => by show _ < set.tcp.due_at.val; rw [tcp]; exact here.idle idle⟩
  turn := fun {s after set due _ _ _ _} public_ here reads turn => by
    obtain ⟨tcp, over, _⟩ := round_reads_tcp reads
    obtain ⟨clock, left, asked⟩ := turn_tcp_rests laws (s := { s with sockets := set }) public_ (by
      show set.tcp.now = _; rw [tcp]) (fun yes => by show set.tcp.due_at.val ≤ _; rw [tcp]; exact (over yes).2) turn
    have kept : TcpInLoop p tcpIdle after := by
      cases due with
      | true =>
        exact ⟨(asked rfl).1, fun idle => by rw [(over rfl).1] at idle; cases idle⟩
      | false =>
        have same := left rfl
        exact ⟨by rw [same, clock]; show TcpDueCovers p set.tcp _; rw [tcp]; exact here.covers,
          fun idle => by rw [same, clock]; show _ < set.tcp.due_at.val; rw [tcp]; exact here.idle idle⟩
    exact ⟨kept, fun _ => kept⟩
  expire := fun here _ => lower_tcp here rfl

omit laws in
/-- What a phase does last: TCP told that it may send is due, and so it is where its two calls ran. -/
private theorem settle_tcp {s out : p.State} {ended : EgressEnd} {marked : Bool} {answer : Bool × Bool}
    (here : TcpInLoop p tcpIdle s) (run : ended.settle p.tcp p.udp s marked = ok (answer, out)) : TcpInLoop p false out := by
  refine ⟨?_, nofun⟩
  obtain ⟨turn, -⟩ | ⟨-, _, _, _, -, over, -, -, rfl⟩ := EgressEnd.settle_ran run
  · cases turn with
    | turn => exact here.covers
    | told => exact .inl (Nat.zero_le _)
  · exact .inl over

private theorem tcp_loop_carries : LoopCarries p isIp now (TcpInLoop p) (TcpInLoop p) where
  phase := fun _ _ => tcp_loop_kept laws
  ended := settle_tcp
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
  have early : s.ifaceState.stack.last_now.val < s.sockets.tcp.due_at.val := by
    cases idle : tcpIdle with
    | true => exact here.idle idle
    | false => exact early rfl idle
  rw [tcp]
  exact TcpDueCovers.at_rest (table := { s.sockets.tcp with now := s.ifaceState.stack.last_now }) here.covers rfl early

omit laws in
/-- The loop leaves TCP out only when its deadline is not over. -/
private theorem TcpDueCovers.in_loop {start : p.State}
    (covers : TcpDueCovers p start.sockets.tcp start.ifaceState.stack.last_now)
    (choice : EgressQueueChoice p.tcp start udpEmpty tcpIdle) : TcpInLoop p tcpIdle start :=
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
      exact Nat.lt_of_not_le this⟩

/-- The saved deadline covers TCP where the loop ends too, a Full or not. -/
theorem egress_loop_tcp_covers {start out : p.State} {before changed noFull : Bool}
    (run : EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start out before changed noFull)
    (here : PublicLoopState p isIp start)
    (covers : TcpDueCovers p start.sockets.tcp start.ifaceState.stack.last_now) :
    TcpDueCovers p out.sockets.tcp out.ifaceState.stack.last_now :=
  have ⟨_, out⟩ := run.keeps laws here (tcp_loop_carries laws) fun _ => covers.in_loop
  out.covers

/-- Where a last round ended the loop, TCP is at rest. -/
private theorem ended_rests {out : p.State}
    (ended : EndedByRound p isIp udpEmpty tcpIdle now (TcpInLoop p tcpIdle) out) :
    TcpAtRest p out.sockets.tcp out.ifaceState.stack.last_now := by
  obtain ⟨_, s, mid, set, due, _, public_, carried, reads, _, rfl, ⟨idle, rfl⟩ | ⟨_, _, turn⟩⟩ := ended.cases
  · obtain rfl : due = false := by cases due <;> simp_all
    have rests := not_due_rests carried reads
    exact rests
  · obtain ⟨tcp, over, _⟩ := round_reads_tcp reads
    obtain ⟨clock, left, asked⟩ := turn_tcp_rests laws (s := { s with sockets := set }) (after := mid)
      (public_.reads reads) (by show set.tcp.now = _; rw [tcp])
      (fun yes => by show set.tcp.due_at.val ≤ _; rw [tcp]; exact (over yes).2) turn
    cases due with
    | true => exact (asked rfl).2 rfl
    | false =>
      change TcpAtRest p mid.sockets.tcp mid.ifaceState.stack.last_now
      rw [clock, left rfl]
      have rests := not_due_rests carried reads
      exact rests

/-- **TCP is at rest where the loop ends**, when no step of it answered Full. -/
theorem egress_loop_tcp_rests {start out : p.State} {before changed noFull : Bool}
    (run : EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start out before changed noFull)
    (none : noFull = true) (here : PublicLoopState p isIp start)
    (covers : TcpDueCovers p start.sockets.tcp start.ifaceState.stack.last_now) :
    TcpAtRest p out.sockets.tcp out.ifaceState.stack.last_now :=
  let ⟨_, _, _, _, ended⟩ := run.last_round laws none here (tcp_loop_carries laws) fun _ => covers.in_loop
  ended_rests laws ended

/-- **Where any loop ends**, TCP is at rest, or the device was full: the text TCP holds back got its time, and its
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
  obtain ⟨_, _, ended | ⟨_, _, _, _, public_, carried, settled⟩⟩ :=
    run.ends laws here (tcp_loop_carries laws) fun _ => covers.in_loop
  · exact .inl (ended_rests laws ended)
  · obtain ⟨-, early⟩ | ⟨-, mid, _, _, turn, -, waits, timers, rfl⟩ := EgressEnd.settle_ran settled
    · exact .inl ((settle_tcp carried settled).covers.at_rest time (early rfl))
    · obtain ⟨m, at_, synced, medium⟩ := public_
      obtain ⟨next, _, follows, _, _, _, _, _, _, _, _, there, synced, _⟩ := laws.lookups turn m at_ synced
      exact .inr ⟨mid, _, ⟨next, there, synced, by rw [follows.base]; exact medium⟩, waits, timers⟩

end StackGlue.Poll
