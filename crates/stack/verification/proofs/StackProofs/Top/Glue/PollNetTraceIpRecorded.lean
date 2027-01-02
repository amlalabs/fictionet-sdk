import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderCall
import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderReceive
import StackProofs.Top.Glue.PollNetTraceIpPollsRan
import StackProofs.Top.Glue.PollRefusedDrain

/-! # The recording device does not change the steps of IP

The recording device answers as the plain one and writes down each call. So a poll on it makes
the very list of steps of IP that the same poll makes on the plain device. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

namespace StackGlue.Poll

open private lent_recorded from StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderStep
open private receive_run release_run nothing_run frame_run receive_frames_recorded from StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderReceive

theorem PublicRecordedRun.from {D : Type} {driver : device.Device D} {now : fictionet_core.Time} {dev next : D}
    {again : List (PublicDeviceEntry D) → List (PublicDeviceEntry D) → Prop}
    (run : PublicRecordedRun driver now dev next again) (l : List (PublicDeviceEntry D)) : ∃ after, again l after :=
  let ⟨_, _, _, _, all⟩ := run
  ⟨_, all l⟩

variable {p : PublicProfile} {now : fictionet_core.Time} {isIp : Bool}

local notation "Entries" => List (PublicDeviceEntry p.D)

theorem lowerStepCalls_recorded {s : stackOn! p.link p.ip} {dev : p.D} {calls : List (IpCallAt p.ip)}
    (made : lowerStepCalls p.driver now s dev = ok calls) (l : Entries) :
    lowerStepCalls (recordingDevice p.driver) now s (dev, l) = ok calls := by
  unfold lowerStepCalls at made ⊢
  obtain ⟨first, prepared, made⟩ := Library.bind_ok_inv made
  obtain ⟨⟨plan, ready⟩, planned, made⟩ := Library.bind_ok_inv made
  rw [prepared, bind_ok, planned, bind_ok]
  simp only [uncurry_apply_pair] at made ⊢
  cases plan with
  | none => exact made
  | some step =>
    obtain ⟨size, sized, made⟩ := Library.bind_ok_inv made
    obtain ⟨⟨room, _⟩, lent, made⟩ := Library.bind_ok_inv made
    dsimp only
    rw [sized, bind_ok]
    rcases lent_recorded lent with ⟨_, _, _, _, rfl, _, all⟩ | ⟨_, _, _, _, rfl, _, all⟩
    · rw [all l, bind_ok]; exact made
    · obtain ⟨_, again, _⟩ := all l
      rw [again, bind_ok]; exact made

theorem tcpStepCalls_recorded {s : p.Iface} {dev : p.D} {set : p.Sockets}
    {calls : List (IpCallAt p.ip)} (made : tcpStepCalls p.driver p.tcp p.udp isIp now s dev set = ok calls) (l : Entries) :
    tcpStepCalls (recordingDevice p.driver) p.tcp p.udp isIp now s (dev, l) set = ok calls := by
  unfold tcpStepCalls at made ⊢
  obtain ⟨⟨offered, _⟩, prepared, made⟩ := Library.bind_ok_inv made
  simp only [uncurry_apply_pair] at made
  obtain ⟨ask, asked, made⟩ := Library.bind_ok_inv made
  rw [prepared, bind_ok]
  simp only [uncurry_apply_pair, asked, bind_ok]
  cases isIp with
  | true =>
    simp only [↓reduceIte] at made ⊢
    obtain ⟨⟨step, ready, unit⟩, planned, made⟩ := Library.bind_ok_inv made
    simp only [uncurry_apply_pair, planned, bind_ok] at made ⊢
    cases step with
    | Emit plan =>
      obtain ⟨⟨room, _⟩, lent, made⟩ := Library.bind_ok_inv made
      dsimp only
      rcases lent_recorded lent with ⟨_, _, _, _, rfl, _, all⟩ | ⟨_, _, _, _, rfl, _, all⟩
      · rw [all l, bind_ok]; exact made
      · obtain ⟨_, again, _⟩ := all l
        rw [again, bind_ok]; exact made
    | _ => exact made
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at made ⊢
    obtain ⟨⟨step, ready, unit⟩, planned, made⟩ := Library.bind_ok_inv made
    simp only [uncurry_apply_pair, planned, bind_ok] at made ⊢
    cases step with
    | Emit plan =>
      obtain ⟨⟨room, _⟩, lent, made⟩ := Library.bind_ok_inv made
      dsimp only
      rcases lent_recorded lent with ⟨_, _, _, _, rfl, _, all⟩ | ⟨_, _, _, _, rfl, _, all⟩
      · rw [all l, bind_ok]; exact made
      · obtain ⟨_, again, _⟩ := all l
        rw [again, bind_ok]; exact made
    | _ => exact made

theorem udpStepCalls_recorded {s : p.Iface} {dev : p.D} {set : p.Sockets}
    {calls : List (IpCallAt p.ip)} (made : udpStepCalls p.driver p.tcp p.udp isIp now s dev set = ok calls) (l : Entries) :
    udpStepCalls (recordingDevice p.driver) p.tcp p.udp isIp now s (dev, l) set = ok calls := by
  unfold udpStepCalls at made ⊢
  obtain ⟨⟨offered, _⟩, prepared, made⟩ := Library.bind_ok_inv made
  rw [prepared, bind_ok]
  simp only [uncurry_apply_pair] at made ⊢
  cases isIp with
  | true =>
    simp only [↓reduceIte] at made ⊢
    obtain ⟨ask, asked, made⟩ := Library.bind_ok_inv made
    obtain ⟨⟨step, ready, unit⟩, planned, made⟩ := Library.bind_ok_inv made
    simp only [uncurry_apply_pair, asked, planned, bind_ok] at made ⊢
    cases step with
    | Emit plan =>
      obtain ⟨⟨room, _⟩, lent, made⟩ := Library.bind_ok_inv made
      dsimp only
      rcases lent_recorded lent with ⟨_, _, _, _, rfl, _, all⟩ | ⟨_, _, _, _, rfl, _, all⟩
      · rw [all l, bind_ok]; exact made
      · obtain ⟨_, again, _⟩ := all l
        rw [again, bind_ok]; exact made
    | _ => exact made
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at made ⊢
    obtain ⟨ask, asked, made⟩ := Library.bind_ok_inv made
    obtain ⟨⟨step, ready, unit⟩, planned, made⟩ := Library.bind_ok_inv made
    simp only [uncurry_apply_pair, asked, planned, bind_ok] at made ⊢
    cases step with
    | Emit plan =>
      obtain ⟨⟨room, _⟩, lent, made⟩ := Library.bind_ok_inv made
      dsimp only
      rcases lent_recorded lent with ⟨_, _, _, _, rfl, _, all⟩ | ⟨_, _, _, _, rfl, _, all⟩
      · rw [all l, bind_ok]; exact made
      · obtain ⟨_, again, _⟩ := all l
        rw [again, bind_ok]; exact made
    | _ => exact made

theorem LowerStepMade.recorded {s : p.State} {steps : List (IpStepMade p.ip p.TransportTurn)}
    (made : LowerStepMade p now s steps) (l : Entries) : LowerStepMade p.recording now (PublicProfile.withEntries s l) steps := by
  obtain ⟨_, _, _, _, ran, made, rfl⟩ := made
  obtain ⟨_, again⟩ := (lower_step_answered ran).recorded.from l
  exact ⟨_, _, _, _, again, lowerStepCalls_recorded made l, rfl⟩

theorem TcpTurnSteps.recorded {may : Bool} {s : p.State} {steps : List (IpStepMade p.ip p.TransportTurn)}
    (made : TcpTurnSteps p isIp now may s steps) (l : Entries) :
    TcpTurnSteps p.recording isIp now may (PublicProfile.withEntries s l) steps := by
  induction made generalizing l with
  | @last s after _ _ ran made ends =>
    obtain ⟨_, _, _, -, all⟩ := tcp_step_recorded ran
    exact .last (after := PublicProfile.withEntries after _) (all l) (tcpStepCalls_recorded made l) ends
  | @sent s after _ _ _ ran made idle due alone _ ih =>
    obtain ⟨entries, _, _, -, all⟩ := tcp_step_recorded ran
    exact .sent (after := PublicProfile.withEntries after (l ++ entries)) (all l) (tcpStepCalls_recorded made l) idle due alone
      (ih (l ++ entries))

theorem UdpTurnSteps.recorded {due : Bool} {s : p.State} {steps : List (IpStepMade p.ip p.TransportTurn)}
    (made : UdpTurnSteps p isIp now due s steps) (l : Entries) :
    UdpTurnSteps p.recording isIp now due (PublicProfile.withEntries s l) steps := by
  induction made generalizing l with
  | @last s after _ _ ran made ends =>
    obtain ⟨_, _, _, -, all⟩ := udp_step_recorded ran
    exact .last (after := PublicProfile.withEntries after _) (all l) (udpStepCalls_recorded made l) ends
  | @sent s after _ _ ran made alone _ ih =>
    obtain ⟨entries, _, _, -, all⟩ := udp_step_recorded ran
    exact .sent (after := PublicProfile.withEntries after (l ++ entries)) (all l) (udpStepCalls_recorded made l) alone
      (ih (l ++ entries))

theorem StepsWhen.imp {im : IpMemory} {T : Type} {asked : Prop} {a b : List (IpStepMade im T) → Prop}
    {steps : List (IpStepMade im T)}
    (x : StepsWhen asked a steps) (so : a steps → b steps) : StepsWhen asked b steps := ⟨fun h => so (x.1 h), x.2⟩

theorem TurnSteps.recorded {one due may changed : Bool} {s : p.State} {steps : List (IpStepMade p.ip p.TransportTurn)}
    (made : TurnSteps p isIp one now due may changed s steps) (l : Entries) :
    TurnSteps p.recording isIp one now due may changed (PublicProfile.withEntries s l) steps := by
  cases made with
  | @tcpFirst mid _ _ _ _ order ran tcp udp =>
    obtain ⟨after, again⟩ := (tcp_leg_answered ran).recorded.from l
    exact .tcpFirst (mid := PublicProfile.withEntries mid after) order again (tcp.imp (·.recorded l)) (udp.imp (·.recorded after))
  | @udpFirst mid _ _ _ _ order ran udp tcp =>
    obtain ⟨after, again⟩ := (udp_leg_answered ran).recorded.from l
    exact .udpFirst (mid := PublicProfile.withEntries mid after) order again (udp.imp (·.recorded l)) (tcp.imp (·.recorded after))

theorem BetweenSteps.recorded {s : p.State} {steps : List (IpStepMade p.ip p.TransportTurn)}
    (made : BetweenSteps p isIp now s steps) (l : Entries) :
    BetweenSteps p.recording isIp now (PublicProfile.withEntries s l) steps := by
  cases made with
  | still asks none_ => exact .still asks none_
  | turn asks some_ left clocked made =>
    exact BetweenSteps.turn (s := PublicProfile.withEntries s l) asks some_ left (clocked.recorded l) (made.recorded l)

theorem DrainSteps.recorded {s : p.State} {steps : List (IpStepMade p.ip p.TransportTurn)}
    (made : DrainSteps p isIp now s steps) (l : Entries) :
    DrainSteps p.recording isIp now (PublicProfile.withEntries s l) steps := by
  have one {s : p.State} {steps} (made : DrainStepMade p isIp now s steps) (l : Entries) :
      DrainStepMade p.recording isIp now (PublicProfile.withEntries s l) steps := by
    obtain ⟨_, mid, _, _, first, between, lower, rfl⟩ := made
    obtain ⟨after, again⟩ := (transports_first_answered first).recorded.from l
    exact ⟨_, PublicProfile.withEntries mid after, _, _, again, between.imp (·.recorded l), lower.imp (·.recorded after), rfl⟩
  induction made generalizing l with
  | @last _ out _ _ ran ends made =>
    obtain ⟨after, again⟩ := (drain_step_answered ran).recorded.from l
    exact .last (out := PublicProfile.withEntries out after) again ends (one made l)
  | @next _ out _ _ _ ran goes made _ ih =>
    obtain ⟨after, again⟩ := (drain_step_answered ran).recorded.from l
    exact .next (out := PublicProfile.withEntries out after) again goes (one made l) (ih after)

variable {udpEmpty tcpIdle : Bool}

theorem RoundSteps.recorded {s : p.State} {before : Bool} {steps : List (IpStepMade p.ip p.TransportTurn)}
    (made : RoundSteps p isIp udpEmpty tcpIdle now s before steps) (l : Entries) :
    RoundSteps p.recording isIp udpEmpty tcpIdle now (PublicProfile.withEntries s l) before steps := by
  cases made with
  | idle due => exact .idle due
  | turn asks active made => exact .turn asks active (made.recorded l)

theorem RoundsSteps.recorded {s : p.State} {before : Bool} {steps : List (IpStepMade p.ip p.TransportTurn)}
    (made : RoundsSteps p isIp udpEmpty tcpIdle now s before steps) (l : Entries) :
    RoundsSteps p.recording isIp udpEmpty tcpIdle now (PublicProfile.withEntries s l) before steps := by
  induction made generalizing l with
  | @stop start out _ _ _ _ done made =>
    obtain ⟨_, -, run⟩ := egress_round_answered done
    obtain ⟨after, again⟩ := run.recorded.from l
    exact .stop (out := PublicProfile.withEntries out after) again (made.recorded l)
  | @next start mid _ _ _ _ advanced made _ ih =>
    obtain ⟨_, -, run⟩ := egress_round_answered advanced
    obtain ⟨after, again⟩ := run.recorded.from l
    exact .next (mid := PublicProfile.withEntries mid after) again (made.recorded l) (ih after)

theorem UntilBlockedSteps.recorded {s : p.State} {before : Bool} {steps : List (IpStepMade p.ip p.TransportTurn)}
    (made : UntilBlockedSteps p isIp udpEmpty tcpIdle now s before steps) (l : Entries) :
    UntilBlockedSteps p.recording isIp udpEmpty tcpIdle now (PublicProfile.withEntries s l) before steps := by
  obtain ⟨_, mid, _, _, _, drained, made, rounds, rfl⟩ := made
  obtain ⟨_, -, -, run⟩ := lower_drain_answered drained
  obtain ⟨after, again⟩ := run.recorded.from l
  exact ⟨_, PublicProfile.withEntries mid after, _, _, _, again, made.recorded l, rounds.imp (·.recorded after), rfl⟩

theorem PhaseSteps.recorded {s : p.State} {before : Bool} {steps : List (IpStepMade p.ip p.TransportTurn)}
    (made : PhaseSteps p isIp udpEmpty tcpIdle now s before steps) (l : Entries) :
    PhaseSteps p.recording isIp udpEmpty tcpIdle now (PublicProfile.withEntries s l) before steps := by
  obtain ⟨settled, mid, _, _, _, _, _, _, ⟨call⟩, run, first, ends, listed, rfl⟩ := made
  obtain ⟨_, -, run⟩ := until_blocked_run_answered run
  obtain ⟨after, again⟩ := run.recorded.from l
  exact ⟨_, PublicProfile.withEntries mid after, _, _, _, _, _, _, .mk call, again, first.recorded l,
    EgressEnd.settle_recorded ends after, listed, rfl⟩

theorem ResumeSteps.recorded {s : p.State} {steps : List (IpStepMade p.ip p.TransportTurn)}
    (made : ResumeSteps p isIp now s steps) (l : Entries) :
    ResumeSteps p.recording isIp now (PublicProfile.withEntries s l) steps := by
  induction made generalizing l with
  | @stop _ finish _ _ _ _ _ _ pulled listed phase made =>
    obtain ⟨_, -, run⟩ := until_blocked_answered phase
    obtain ⟨after, again⟩ := run.recorded.from l
    exact .stop (finish := PublicProfile.withEntries finish after) pulled listed again (made.recorded l)
  | @again _ mid _ _ _ _ _ _ _ pulled listed phase made _ ih =>
    obtain ⟨_, -, run⟩ := until_blocked_answered phase
    obtain ⟨after, again⟩ := run.recorded.from l
    exact .again (mid := PublicProfile.withEntries mid after) pulled listed again (made.recorded l) (ih after)

theorem EgressSteps.recorded {s : p.State} {before : Bool} {steps : List (IpStepMade p.ip p.TransportTurn)}
    (made : EgressSteps p isIp udpEmpty now s before steps) (l : Entries) :
    EgressSteps p.recording isIp udpEmpty now (PublicProfile.withEntries s l) before steps := by
  obtain ⟨idle, mid, changed, resume, first, rest, choice, run, a, b, rfl⟩ := made
  obtain ⟨_, -, run⟩ := until_blocked_answered run
  obtain ⟨after, again⟩ := run.recorded.from l
  exact ⟨idle, PublicProfile.withEntries mid after, changed, resume, first, rest, choice, again, a.recorded l,
    b.imp (·.recorded after), rfl⟩

theorem FrameSteps.recorded {acquiring : Bool} {s : p.State} {steps : List (IpStepMade p.ip p.TransportTurn)}
    (made : FrameSteps p isIp acquiring now s steps) (l : Entries) :
    FrameSteps p.recording isIp acquiring now (PublicProfile.withEntries s l) steps := by
  induction made generalizing l with
  | stop none_ => exact .stop (receive_run none_ l)
  | frame taken made delivered release _ ih =>
    exact .frame (receive_run taken l) made delivered (release_run release _) (ih _)

theorem ReceiveSteps.recorded {cfg : p.Iface} {eff : fictionet_core.Time} {dev : p.D} {first : p.Sockets} {acquiring : Bool}
    {input : PollEgressInput p.link p.ip p.D p.TM p.UM p.TE p.UE p.B p.G p.C p.O p.U p.P p.Rows p.Addr}
    {steps : List (IpStepMade p.ip p.TransportTurn)} (made : ReceiveSteps p cfg eff dev first acquiring input steps) (l : Entries) :
    ∃ after, ReceiveSteps p.recording cfg eff (dev, l) first acquiring (input.recorded after) steps := by
  cases made with
  | @regular _ _ _ _ _ _ _ _ rx _ _ _ medium firstPull first_ ran taken pulled pull =>
    obtain ⟨after, again⟩ := (receive_frames_recorded ran).from l
    exact ⟨after, .regular (rx := PublicProfile.withEntries rx after) medium firstPull first_ again (taken.recorded l) pulled pull⟩
  | @acquiring _ _ _ _ _ _ _ _ _ _ _ _ rx _ _ _ firstPull first_ prepare enter ran taken leave lastPull last_ medium =>
    obtain ⟨after, again⟩ := (receive_frames_recorded ran).from l
    exact ⟨after, .acquiring (rx := PublicProfile.withEntries rx after) firstPull first_ prepare enter again (taken.recorded l)
      leave lastPull last_ medium⟩

private theorem entry_sockets_recorded {cfg : p.Iface} {before first : p.Sockets} {acquiring : Bool}
    (entry : EntrySockets p cfg before acquiring first) : EntrySockets p.recording cfg before acquiring first := by
  cases entry with
  | matched same => exact .matched same
  | regular other boot sync => exact .regular other boot sync
  | acquiring other boot prepare => exact .acquiring other boot prepare

theorem PollSteps.recorded {s : p.State} {timestamp : fictionet_core.Time} {steps : List (IpStepMade p.ip p.TransportTurn)}
    (made : PollSteps p s timestamp steps) (l : Entries) :
    PollSteps p.recording (PublicProfile.withEntries s l) timestamp steps := by
  obtain ⟨eff, timed, cfg, acquiring, first, input, routes, receive, egress, advance, owed, entry, before, a, b, c, rfl⟩ := made
  obtain ⟨after, again⟩ := (poll_before_egress_recorded before).from l
  obtain ⟨_, _, _, _, _, _, advance', owed', entry', b', _⟩ := poll_before_egress_steps (p := p.recording)
    (start := PublicProfile.withEntries s l) (input := input.recorded after) again
  obtain ⟨list, listed⟩ := b.recorded l
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (advance.symm.trans advance')
  obtain rfl := Library.ok_inj (owed.symm.trans owed')
  have sockets_ := entry_sockets_recorded entry
  obtain ⟨rfl, rfl⟩ := sockets_.one entry'
  obtain ⟨same, rfl⟩ := listed.one b'
  exact ⟨eff, timed, cfg, _, _, input.recorded after, routes, _, egress, advance, owed, sockets_, again, a, b', c.recorded after, rfl⟩

theorem PollEgressSteps.recorded {s : p.State} {timestamp : fictionet_core.Time} {steps : List (IpStepMade p.ip p.TransportTurn)}
    (made : PollEgressSteps p s timestamp steps) (l : Entries) :
    PollEgressSteps p.recording (PublicProfile.withEntries s l) timestamp steps := by
  obtain ⟨eff, timed, cfg, synced, isIp, entry, mid, changed, swept, answer, out, acquiring, first, routes, pull, egress, run,
    sockets_, a, b, c, rfl⟩ := made
  obtain ⟨after, again⟩ := (egress_loop_recorded run.loop).from l
  exact ⟨eff, timed, cfg, synced, isIp, PublicProfile.withEntries entry l, PublicProfile.withEntries mid after, changed, swept,
    answer, PublicProfile.withEntries out after, acquiring, first, routes, pull, egress,
    { run with
      device := congrArg (·, l) run.device
      loop := again
      final := by
        have same := run.final
        cases out; cases mid; cases same; rfl }, entry_sockets_recorded sockets_, a, b, c.recorded l, rfl⟩

theorem SingleFrameSteps.recorded {acquiring active : Bool} {eff : fictionet_core.Time} {ready : p.State}
    {steps : List (IpStepMade p.ip p.TransportTurn)} (made : SingleFrameSteps p acquiring active eff ready steps) (l : Entries) :
    SingleFrameSteps p.recording acquiring active eff (PublicProfile.withEntries ready l) steps := by
  cases made with
  | empty none_ => exact .empty (receive_run none_ l)
  | frame taken enter made deliver leave pulled => exact .frame (receive_run taken l) enter made deliver leave pulled

theorem PollIngressSingleSteps.recorded {s : p.State} {timestamp : fictionet_core.Time} {steps : List (IpStepMade p.ip p.TransportTurn)}
    (made : PollIngressSingleSteps p s timestamp steps) (l : Entries) :
    PollIngressSingleSteps p.recording (PublicProfile.withEntries s l) timestamp steps := by
  obtain ⟨eff, timed, cfg, acquiring, active, ready, frame, answer, out, first, routes, pull, single, run, sockets_, a, b, c,
    rfl⟩ := made
  obtain ⟨after, received⟩ : ∃ after, IngressSingleReceive (recordingDevice p.driver) p.tcp p.udp acquiring active eff
      (PublicProfile.withEntries ready l) frame answer (PublicProfile.withEntries out after) := by
    cases run.receive with
    | empty receive total finish totalAfter =>
      obtain ⟨after, again⟩ := (nothing_run receive).from l
      exact ⟨after, .empty (ready := PublicProfile.withEntries ready l) again total finish totalAfter⟩
    | frame receive total enter deliver leave release pull finish totalAfter =>
      obtain ⟨after, _, taken, released⟩ := (frame_run receive release).from l
      exact ⟨after, .frame (ready := PublicProfile.withEntries ready l) taken total enter deliver leave released pull finish
        totalAfter⟩
  exact ⟨eff, timed, cfg, acquiring, active, PublicProfile.withEntries ready l, frame, answer, PublicProfile.withEntries out after,
    first, routes, pull, single, ⟨run.advance, run.routes, run.entry, congrArg (·, l) run.device, received⟩,
    entry_sockets_recorded sockets_, a, b, c.recorded l, rfl⟩

#print axioms PollSteps.recorded
#print axioms PollEgressSteps.recorded
#print axioms PollIngressSingleSteps.recorded

end StackGlue.Poll
