import StackProofs.Top.Accept.EgressRan
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.SettledPollDue
import StackProofs.Top.Accept.TcpAtRest
import StackProofs.Top.Accept.TurnsLeft
import StackProofs.Top.Glue.LoopQuietTold
import StackProofs.Top.Glue.PlacesHeld
import StackProofs.Top.Glue.PutOffWaitsPolls
import StackProofs.Top.Glue.PathsWaitKept
import StackProofs.Top.Glue.PollNetTraceTurnStarts
import StackProofs.Top.Glue.QuietAt
import StackProofs.Top.Glue.QuietRows

/-! # Where the rounds of a poll first stop

`CallRan.stopped_at`: what `StoppedAt` says of each poll whose frames the device all took. `CallRan.quiet_at`: of one that sent
less inside the host than one has to, what `QuietAt` says. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerTop StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {isIp udpEmpty tcpIdle : Bool} {now : fictionet_core.Time} {last : EgressEnd} {start mid : p.State}

private theorem rests {Rest : stackOn! p.link p.ip → Prop} (kept : RestKept p isIp now Rest)
    (quiet : LoopQuiet p isIp now last udpEmpty tcpIdle start mid) (here : PublicLoopState p isIp start) :
    StackEffect.owesNow mid.ifaceState.stack = ok false ∧ Rest mid.ifaceState.stack :=
  have laws := public_poll_step_laws p
  have ⟨_, _, _, _, _, ended⟩ := quiet.keeps laws (Between := fun _ _ => True)
    ⟨fun _ _ => kept.loop, fun _ _ => trivial, fun _ _ _ => trivial⟩ here trivial
  ended.rests kept

/-- The sending side does not move the clock of the stack, and Link learns no link address in it. -/
private theorem learns {clock : U64} {a : p.link.State} : LinkSends fun now link => now = clock ∧ NoneLearned a link where
  want before ran := ⟨before.1, before.2.trans (LookupsKept.want ran).learns⟩
  send_to before ran := ⟨before.1, before.2.trans (LookupsKept.send_to ran).learns⟩
  wrap_resolved before ran := ⟨before.1, before.2.trans (LookupsKept.wrap_resolved ran).learns⟩
  advance before ran := ⟨before.1, before.2.trans (.advance ran)⟩
  prepare before ran := ⟨before.1, before.2.trans (LookupsKept.prepare ran).learns⟩
  emit before ran := ⟨before.1, before.2.trans (LookupsKept.emit ran).learns⟩
  want_retry before ran := ⟨before.1, before.2.trans (LookupsKept.want_retry ran).learns⟩
  header before ran := ⟨before.1, before.2.trans (LookupsKept.header ran).learns⟩
  wrap before ran := ⟨before.1, before.2.trans (LookupsKept.wrap ran).learns⟩
  pull before ran := ⟨before.1, before.2.trans (.pull ran)⟩

variable {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}

/-- The loop of such a poll, up to where its rounds first stop and, with turns inside the host left, to its end. -/
private theorem CallRan.stops (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    (sending : sends step.call = true) (took : step.refused = []) :
    ∃ timestamp isIp udpEmpty tcpIdle now start out mid pulled last mb mm received quiet rest,
      LoopBegun p before timestamp isIp udpEmpty pulled now start ∧ isIp = isIpMediumBool m.base.medium ∧
      PublicLoopState p isIp start.begun ∧ EgressQueueChoice p.tcp start udpEmpty tcpIdle ∧
      LoopQuiet p isIp now last udpEmpty tcpIdle start.begun mid ∧
      (out.ifaceState.local_turns < iface.egress.LOCAL_TURN_LIMIT → LoopAfter p isIp now mid out ∧ ∃ asked, last = .quiet asked) ∧
      (∃ swept, sockets.upper.SocketSet.end_egress_poll p.tcp p.udp out.sockets out.ifaceState.stack.last_now =
        ok (swept, after.sockets)) ∧
      after.ifaceState = out.ifaceState ∧ StoppedAt m next seen start.begun mid mb mm received quiet rest := by
  have laws := public_poll_step_laws p
  have reached := c.stood.with_.reached
  obtain ⟨_, made, rows⟩ := c.ordered.valid.ipSteps
  obtain ⟨_, _, _, _, _, _, ⟨_, _, _, _, begins, listed, none_, egress, -, loop⟩, sweep, iface⟩ := c.ran.egress_ran sending took
    made
  have ⟨kind, start⟩ := begins.public_ reached
  have here := start.begun
  obtain ⟨settle, _, _, _, choice, quiet, lookups, ends⟩ := egress.quiet_row laws loop here
  obtain ⟨_, _, _, _, _, parts, received, between, rest, unread, reachedBegun, there, placed⟩ :=
    rows.models.quiet_parts listed none_ egress.no_frames settle lookups
  have messages := PutOffWaits.polls p m.base.medium
  have first := messages.loop_begun (PutOffWaits.entered c.stood.link.putOff) begins
  have ⟨_, _, _, _, message, _⟩ := quiet.keeps laws (messages.carries kind).quiet here first
  have over := (lookups_over_intake p).loop_begun (lookups_over_entered c.stood.link.over) begins
  have ⟨_, _, _, _, ⟨turn, ⟨clock, places⟩, nonePutOff⟩, _⟩ := quiet.keeps laws
    (places_carried m.base.medium kind) here
    ⟨by rw [over]; nofun, ⟨rfl, .refl (begins.pulled reached).1.places⟩, fun _ _ put => (first.unresolved put).2⟩
  have ⟨owes, lower⟩ := rests lower_rest_kept quiet here
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, begins, kind, here, choice, quiet, ends, sweep, iface,
    { parts, unread, received, placed, quiet := between, rest, reachedBegun, reached := there, clock, places := clock ▸ places
      nonePutOff, turn, owes, lower, message }⟩

/-- **A poll that sends, whose frames the device all took**, comes to a state where its rounds first stop. -/
theorem CallRan.stopped_at (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    (sending : sends step.call = true) (took : step.refused = []) :
    ∃ begun mid mb mm received quiet rest, StoppedAt m next seen begun mid mb mm received quiet rest :=
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, at_⟩ := c.stops sending took
  ⟨_, _, _, _, _, _, _, at_⟩

/-- **One that sent less inside the host than one has to** comes to a state where nothing more could go. -/
theorem CallRan.quiet_at (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    (sending : sends step.call = true) (took : step.refused = []) (room : ¬ InsideFull (recordsSeen seen items)) :
    ∃ begun mid mb mm received quiet rest, QuietAt m next seen begun mid after mb mm received quiet rest := by
  have laws := public_poll_step_laws p
  have stood := c.stood
  have reached := stood.with_.reached
  have left := c.ran.turns_left c.ordered.valid reached sending took room
  obtain ⟨_, isIp, udpEmpty, _, now, begun, out, mid, _, _, _, _, _, _, _, begins, kind, here, choice, quiet, ends, ⟨_, sweep⟩,
    iface, at_⟩ :=
    c.stops sending took
  obtain ⟨ran, _, rfl⟩ := ends (iface ▸ left)
  -- What the calls between two polls left true comes to where the loop began, and so to `mid`.
  have waits {Before Waits : stackOn! p.link p.ip → p.Sockets → Prop} (kept : WaitsKept p Before Waits)
      (stands : WaitsStand Waits before.ifaceState.stack before.sockets)
      (later : ∀ t : U64, before.ifaceState.stack.last_now.val < t.val →
        Before { before.ifaceState.stack with last_now := t } before.sockets) :
      WaitsInStep Waits mid.ifaceState.stack mid.sockets :=
    have polls := kept.polls m.base.medium
    have ⟨_, _, _, _, held, _⟩ := quiet.keeps laws (polls.carries kind).quiet here
      (polls.begun (polls.loop_begun (start := begun) (kept.entered stands reached.lower.ready later) begins))
    held
  have ⟨afterClock, taught⟩ := ran.keeps_link learns ⟨rfl, .refl mid.ifaceState.stack.link⟩
  rw [← iface] at afterClock taught
  have later : before.ifaceState.stack.last_now.val ≤ begun.ifaceState.stack.last_now.val := by
    have now_ : after.ifaceState.stack.last_now = begun.ifaceState.stack.last_now := afterClock.trans at_.clock
    rw [← now_]; exact last_now_later reached c.there call
  have ⟨midState, _, _, _, _, tcp⟩ := quiet.keeps laws (tcp_loop_carries laws).quiet here
    ((stood.with_.tcpDue.at_begun begins reached later).in_loop choice)
  have ⟨_, _, _, empty, since, udp⟩ := quiet.keeps laws (udp_since_carries begun.sockets.udp) here (.refl _)
  have leftOut : udpEmpty = true → ∃ us, sockets.udp.UdpSockets.waiting p.udp us = ok false ∧
      UdpSocketsPollFrame p.udp us begun.sockets.udp := by
    cases begins with
    | poll entry => exact poll_before_egress_leaves_udp_out entry
    | egress => exact nofun
  exact ⟨begun.begun, mid, _, _, _, _, _, {
    toStoppedAt := at_
    clockAfter := afterClock.trans at_.clock
    learns := taught
    after_ran := ⟨isIp, now, out, _, _, midState, ran, sweep, iface, rfl⟩
    tcp := QuietRound.tcp_rests laws tcp
    udp := fun told _ read => QuietRound.udp_later udp at_.reached.udp.carrier.table (PublicPollAt.clock_early at_.reached)
      (fun out =>
      have ⟨us, none_, frame⟩ := leftOut (empty out)
      ⟨us, none_, frame.trans since⟩) told read
    unowed := quiet.told begins.told
    datagrams := waits (DatagramsWait.kept p) stood.datagramPaths (DatagramsWait.later stood.datagramPaths)
    paths := waits (PathsWait.kept p) stood.paths (PathsWait.later reached stood.tcp_clock stood.paths) }⟩

#print axioms CallRan.stopped_at
#print axioms CallRan.quiet_at

end StackAccept
