import StackProofs.Top.Glue.OwedKept
import StackProofs.Top.Glue.PollEndWakeTcp
import StackProofs.Top.Glue.PollEndWakeUdp
import StackProofs.Top.Glue.PollPublicTableClock
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimePhases
import StackProofs.Top.Glue.PollUdpRetryClock
import TcpLayer.Top.Calls.OwesNone

/-! # The transports of a program without sockets have nothing to send

`TransportsRest`: TCP owes nothing up to the stack's clock, and UDP has no socket. The egress loop keeps it, and there the
transports' turn between two frames of the layers below sends nothing. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {s out : p.State} {now : fictionet_core.Time} {isIp : Bool} {went : iface.Went}

structure TransportsRest (s : p.State) : Prop where
  tcp : TcpTop.OwesNone p.tcp.fictionet_layer_tcpmemoryMemoryInst s.ifaceState.stack.last_now.val s.sockets.tcp.host
  udp : s.sockets.udp.count = 0#usize

/-- What TCP owes at the stack's clock `now` it owed before. -/
def OwesNoMore (now : U64) (before after : p.Sockets) : Prop := ∀ {t start}, Machines.callTime now ≤ t →
  TcpTop.OwedFromPutOff p.tcp.fictionet_layer_tcpmemoryMemoryInst t (fun _ _ => False) start before.tcp.host →
    TcpTop.OwedFromPutOff p.tcp.fictionet_layer_tcpmemoryMemoryInst t (fun _ _ => False) start after.tcp.host

/-- The transports have what they had, at the same time. -/
structure TransportsLeft (before after : p.State) : Prop where
  clock : after.ifaceState.stack.last_now = before.ifaceState.stack.last_now
  tcp : OwesNoMore before.ifaceState.stack.last_now before.sockets after.sockets
  udp : after.sockets.udp.count = before.sockets.udp.count

namespace TransportsRest

theorem left {after : p.State} (rests : TransportsRest s) (left : TransportsLeft s after) : TransportsRest after where
  tcp := left.clock ▸ rests.tcp.imp fun _ kept => kept.imp_right (left.tcp (Nat.min_le_left ..))
  udp := left.udp.trans rests.udp

/-- TCP finds nothing to send. -/
theorem tcp_step {after : p.State} (rests : TransportsRest s) (here : PublicTurnState p isIp s)
    (ran : iface.egress.InterfaceOf.tcp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets =
      ok (went, after.toTuple)) : went = .Nothing ∧ TransportsRest after := by
  obtain ⟨⟨_, at_, turn⟩, -⟩ := here
  obtain ⟨_, _, prepare, found⟩ := tcp_step_prepares ran
  obtain ⟨none_, tcp⟩ := rests.tcp.prepare (at_.tcp_rel turn.synced) (Nat.min_le_left ..) prepare
  obtain ⟨-, went, stack, host⟩ := found.resolve_right fun some_ => some_.1 none_
  exact ⟨went, by rw [stack, host]; exact tcp,
    (udpTcpStep_aged p.storage.udpLayer p.storage.udpEntries ran).count.trans rests.udp⟩

/-- What each part of a phase does. -/
theorem phase (medium : fictionet_layer_link.Medium) : PhaseKept p medium TransportsRest where
  tcp here rests ran := (rests.tcp_step here ran).2
  udp here rests ran := rests.left
    { clock := udp_step_keeps_clock ran
      tcp := udp_step_keeps_owed here (fun _ => trivial) ran
      udp := (udpStep_aged p.storage.udpLayer p.storage.udpEntries ran).count }
  withTcp rests same := ⟨same.symm ▸ rests.tcp, rests.udp⟩
  lower _ _ rests ran := rests.left ⟨lower_step_keeps_last_now ran, fun _ => id, rfl⟩
  inside here rests settles := rests.left
    { clock := (here.settles_unasked (public_poll_step_laws p) settles).clock
      tcp := inside_keeps_owed here settles
      udp := by
        obtain ⟨call⟩ := settles
        exact (udpReceiveUpper_aged p.storage.udpLayer p.storage.udpEntries (StackEffect.Tx.SettlesInside.of_due call).heard).count }
  clocks _ rests clocked := by cases clocked; exact ⟨rests.tcp, rests.udp⟩
  gave rests := ⟨rests.tcp, rests.udp⟩

/-- **The transports' turn finds nothing.** -/
theorem between (rests : TransportsRest s) (here : PublicLowerState p isIp s)
    (ran : betweenFrames isIp p.driver now p.tcp p.udp s = ok (went, out)) : went = .Nothing ∧ TransportsRest out := by
  cases between_ran.mp ran with
  | still => exact ⟨rfl, rests⟩
  | @turn due start mid gave sent asks _ _ clocked turned =>
    obtain ⟨due, waits⟩ := due
    have there := here.clocks (public_poll_step_laws p) clocked
    have begun : TransportsRest start := by cases clocked; exact ⟨rests.tcp, rests.udp⟩
    obtain rfl : waits = false := by
      have asked := (transports_ask.mp asks).2
      split at asked
      · unfold sockets.udp.UdpSockets.waiting at asked
        rw [ite_eq_left rests.udp] at asked
        exact (Library.ok_inj asked).symm
      · exact (Library.ok_inj asked).symm
    have after := (phase .Ip).turn there begun turned
    obtain ⟨rfl, rfl⟩ : gave = .Nothing ∧ sent = false := by
      rw [turn_udp_skipped_eq true] at turned
      split at turned
      · obtain ⟨set, _, _, run, -, -, rfl⟩ := tcp_turn_to_run turned
        cases run with
        | stop _ step => exact ⟨(begun.tcp_step (after := ⟨_, _, set⟩) there step).1, rfl⟩
        | @sentIdle _ _ _ _ _ set' _ _ step | @sentYield _ _ _ _ _ set' _ _ step | @sentMore _ _ _ _ _ _ _ set' _ _ _ _ _ step =>
          cases (begun.tcp_step (after := ⟨_, _, set'⟩) there step).1
      · cases mid; cases Library.ok_inj turned; exact ⟨rfl, rfl⟩
    exact ⟨rfl, after⟩

/-- What the end of a phase does. -/
private theorem ends : SettleKeeps p.tcp p.udp fun s => PublicLoopState p true s ∧ TransportsRest s where
  place taken held := ⟨held.1.place (public_poll_step_laws p) taken, held.2.left (by
    exact ⟨by rw [taken.frame], fun _ => id, rfl⟩)⟩
  lookups turn held := ⟨held.1.lookups (public_poll_step_laws p) turn, held.2.left (by
    cases turn with
    | turn => exact ⟨rfl, fun _ => id, rfl⟩
    | told _ _ _ above =>
      exact ⟨rfl, fun _ => unblocked_keeps_owed above, (udpSocketUnblocked_aged p.storage.udpLayer above).count⟩)⟩
  textWaits waits held := ⟨(public_loop_settles (public_poll_step_laws p)).textWaits waits held.1,
    held.2.left ⟨rfl, fun by_ kept => kept.of_held_text_waits p.storage.tcpLayer by_ waits, rfl⟩⟩
  runTimers timers held := ⟨(public_loop_settles (public_poll_step_laws p)).runTimers timers held.1,
    held.2.left ⟨rfl, fun by_ kept => kept.of_run_timers p.storage.tcpLayer by_ timers, rfl⟩⟩

private theorem carries (kind : isIp = isIpMediumBool .Ip) :
    LoopCarries p isIp now (fun _ => TransportsRest) (fun _ => TransportsRest) where
  phase _ _ := (phase .Ip).loop kind
  ended here rests settled := by obtain rfl := kind; exact (EgressEnd.settle_keeps ends settled ⟨here, rests⟩).2
  again here rests pulled := rests.left ⟨(pull_phase_tcp_polled (reads := 0#u64) p.storage.tcpLayer.rows p.storage.tcpEntries here.1.choose_spec.1.lower.maxTime pulled).2,
    fun by_ => pull_phase_keeps_owed by_ pulled,
    (udpPullPhase_aged p.storage.udpLayer p.storage.udpEntries pulled).count⟩

/-- **The egress loop.** -/
theorem loop {udpEmpty before changed : Bool} (rests : TransportsRest s) (here : PublicLoopState p true s)
    (run : EgressLoopRun p.driver now p.tcp p.udp true udpEmpty s out before changed) : TransportsRest out := by
  have ⟨_, answered, _⟩ := egress_loop_answered run
  exact (answered.keeps (public_poll_step_laws p) here (carries rfl) fun _ _ => { rests with }).2

/-- **To the end of the poll** TCP owes nothing. -/
theorem spent {udpEmpty before changed swept : Bool} {after : p.Sockets} (rests : TransportsRest s) (here : PublicLoopState p true s)
    (clocked : s.sockets.tcp.now = s.ifaceState.stack.last_now)
    (run : EgressLoopRun p.driver now p.tcp p.udp true udpEmpty s out before changed)
    (sweep : sockets.upper.SocketSet.end_egress_poll p.tcp p.udp out.sockets out.ifaceState.stack.last_now = ok (swept, after)) :
    after.tcp.host.owed_len = 0#usize := by
  have clock := egress_loop_table_clock run here.1.choose_spec.1.lower.maxTime clocked
  have by_ : Machines.callTime out.ifaceState.stack.last_now ≤ out.ifaceState.stack.last_now.val := Nat.min_le_left ..
  exact TcpTop.OwesNone.owed p.storage.tcpLayer ((rests.loop here run).tcp.imp fun _ kept =>
    kept.imp_right (end_poll_keeps_owed by_ (by rw [clock]; exact by_) sweep))

#print axioms between
#print axioms spent

end TransportsRest

/-- Between two calls: no socket was ever opened, and TCP owes nothing. -/
structure SocketsUnused (s : p.State) : Prop where
  clock : s.sockets.tcp.host.clock.val ≤ s.ifaceState.stack.last_now.val
  owed : s.sockets.tcp.host.owed_len = 0#usize
  unnamed : ∀ i row, TcpLayerTopInv.SlotSome p.tcp.fictionet_layer_tcpmemoryMemoryInst s.sockets.tcp.host i row →
    row.generation = 0#u64
  udp : s.sockets.udp.count = 0#usize

/-- So nothing of theirs is to send when a poll has set the clocks. -/
theorem SocketsUnused.rests {timed : p.Iface} {micros : U64} {m : PublicModel p} (unused : SocketsUnused s)
    (later : s.ifaceState.stack.last_now.val ≤ timed.stack.last_now.val)
    (at_ : PublicPollAt p ⟨timed, s.dev, clockedSockets s.sockets timed.stack.last_now micros⟩ m) :
    TransportsRest (p := p) ⟨timed, s.dev, clockedSockets s.sockets timed.stack.last_now micros⟩ where
  tcp := (TcpTop.OwesNone.of_unnamed at_.tcp.1 (by have := at_.clock_early; dsimp only at this; omega)
    (unused.clock.trans later) unused.owed unused.unnamed).imp fun _ kept => kept.imp_right TcpTop.OwedFromPutOff.at_mtu.mp
  udp := unused.udp

end StackAccept
