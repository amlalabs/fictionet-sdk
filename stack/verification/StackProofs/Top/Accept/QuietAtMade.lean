import StackProofs.Top.Accept.EgressRan
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.SettledPollDue
import StackProofs.Top.Accept.TcpAtRest
import StackProofs.Top.Glue.LoopQuietTold
import StackProofs.Top.Glue.PlacesHeld
import StackProofs.Top.Glue.PutOffWaitsPolls
import StackProofs.Top.Glue.PathsWaitKept
import StackProofs.Top.Glue.PollNetTraceTurnStarts
import StackProofs.Top.Glue.QuietAt
import StackProofs.Top.Glue.QuietRows

/-! # A poll whose frames the device all took comes to a state where nothing more could go

`CallRan.quiet_at`: of each such poll, what `QuietAt` says. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerTop StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {isIp udpEmpty tcpIdle : Bool} {now : time.Instant} {start mid : p.State}

private theorem rests {Rest : Stack p.R p.MB → Prop} (kept : RestKept p isIp now Rest)
    (quiet : LoopQuiet p isIp now udpEmpty tcpIdle start mid) (here : PublicLoopState p isIp start) :
    StackEffect.owesNow mid.ifaceState.stack = false ∧ Rest mid.ifaceState.stack :=
  have laws := public_poll_step_laws p
  have ⟨_, _, _, _, _, ended⟩ := quiet.keeps laws (Between := fun _ _ => True)
    ⟨fun _ _ => kept.loop laws, fun _ => trivial, fun _ _ _ => trivial⟩ here trivial
  ended.rests kept

/-- The sending side does not move the clock of the stack, and Link learns no link address in it. -/
private theorem learns {clock : U64} {a : LinkLayerState.ArrayLink} : LinkSends fun now link => now = clock ∧ NoneLearned a link where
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

/-- **A poll that sends, whose frames the device all took**, comes to a state where nothing more could go. -/
theorem CallRan.quiet_at (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    (sending : sends step.call = true) (took : step.refused = []) :
    ∃ begun mid mb mm received quiet rest, QuietAt m next seen begun mid after mb mm received quiet rest := by
  have laws := public_poll_step_laws p
  have stood := c.stood
  have reached := stood.with_.reached
  obtain ⟨_, made, rows⟩ := c.ordered.valid.ipSteps
  obtain ⟨timestamp, isIp, udpEmpty, now, begun, out, ⟨received, _, _, _, begins, listed, none_, egress, loop⟩, ⟨_, sweep⟩, iface⟩ :=
    c.ran.egress_ran sending took made
  obtain ⟨lowerFirst, _, mid, choice, quiet, lookups, ran⟩ := egress.quiet_row loop
  obtain ⟨_, _, _, _, _, parts, before_, between, last, unread, thereBegun, thereMid, placed⟩ :=
    rows.models.quiet_parts listed none_ (fun step here => (egress.along step here).1) lowerFirst lookups
  have ⟨kind, here⟩ := begins.public_ reached
  -- What the calls between two polls left true comes to `begun`, and so to `mid`.
  have waits {Before Waits : Stack p.R p.MB → p.Sockets → Prop} (kept : WaitsKept p Before Waits)
      (stands : WaitsStand Waits before.ifaceState.stack before.sockets)
      (later : ∀ t : U64, before.ifaceState.stack.last_now.val < t.val →
        Before { before.ifaceState.stack with last_now := t } before.sockets) :
      WaitsInStep Waits mid.ifaceState.stack mid.sockets :=
    have polls := kept.polls m.base.medium
    have ⟨_, _, _, _, held, _⟩ := quiet.keeps laws (polls.carries kind).quiet here
      (polls.loop_begun (kept.entered stands reached.lower.ready later) begins)
    held
  have messages := PutOffWaits.polls p m.base.medium
  have first := messages.loop_begun (PutOffWaits.entered stood.link.putOff) begins
  have ⟨_, _, _, _, message, _⟩ := quiet.keeps laws (messages.carries kind).quiet here first
  have over := (lookups_over_intake p).loop_begun (lookups_over_entered stood.link.over) begins
  have ⟨midState, _, _, _, ⟨turn, ⟨clock, places⟩, nonePutOff⟩, _⟩ := quiet.keeps laws
    (places_carried (start := begun.ifaceState.stack.link) (clock := begun.ifaceState.stack.last_now) m.base.medium kind) here
    ⟨by rw [over]; nofun, ⟨rfl, .refl (begins.pulled reached).1⟩, fun _ _ put => (first.unresolved put).2⟩
  have ⟨afterClock, taught⟩ := ran.keeps_link learns ⟨rfl, .refl mid.ifaceState.stack.link⟩
  rw [← iface] at afterClock taught
  have later : before.ifaceState.stack.last_now.val ≤ begun.ifaceState.stack.last_now.val := by
    rw [← clock, ← afterClock]; exact last_now_later reached c.there call
  have ⟨_, _, _, _, _, tcp⟩ := quiet.keeps laws (tcp_loop_carries laws).quiet here
    ((stood.with_.tcpDue.at_begun begins later).in_loop choice)
  have ⟨owes, lower⟩ := rests lower_rest_kept quiet here
  have unowed := quiet.told begins.told
  have table := thereBegun.udp.carrier.table.rowCount
  have ⟨_, _, _, empty, ⟨_, since⟩, udp⟩ := quiet.keeps laws (udp_since_carries begun.sockets.udp) here ⟨⟨_, table⟩, .refl _⟩
  have leftOut : udpEmpty = true → ∃ us, sockets.udp.UdpSockets.waiting p.udp us = ok false ∧
      UdpSocketsPollFrame p.udp us begun.sockets.udp := by
    cases begins with
    | poll entry => exact poll_before_egress_leaves_udp_out reached entry
    | egress => exact nofun
  exact ⟨begun, mid, _, _, _, _, _, {
    parts, received := before_, placed, quiet := between, rest := last, unread, reachedBegun := thereBegun, reached := thereMid
    clock := ⟨clock, afterClock.trans clock⟩
    places := clock ▸ places
    nonePutOff
    learns := taught
    after_ran := ⟨isIp, now, out, _, _, midState, ran, sweep, iface, rfl⟩
    turn, owes, lower
    ip := (rests ip_rest_kept quiet here).2
    tcp := tcp.tcp_rests laws
    udp := fun told _ read => udp.udp_later thereMid.udp.carrier.table (PublicPollAt.clock_early thereMid) (fun out =>
      have ⟨us, none_, frame⟩ := leftOut (empty out)
      ⟨us, none_, frame.trans since⟩) told read
    unowed
    datagrams := waits (DatagramsWait.kept p) stood.datagramPaths (DatagramsWait.later stood.datagramPaths)
    paths := waits (PathsWait.kept p) stood.paths (PathsWait.later reached stood.tcp_clock stood.paths)
    message }⟩

#print axioms CallRan.quiet_at

end StackAccept
