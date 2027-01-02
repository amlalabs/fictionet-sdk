import IpLayer.Top.Join.V6UpFromBelow
import StackProofs.Effect.Iface.AddressingRead
import StackProofs.Top.Accept.AnswersSince
import StackProofs.Top.Accept.DeviceClock
import StackProofs.Top.Accept.MessagesCounted
import StackProofs.Top.Accept.MessagesPrefix
import StackProofs.Top.Accept.OwedMessages

/-! # A poll that sends writes the answers IP owes, in order

`StillOwes.answered`: the answers owed before the poll, and behind them those to the packets it reads. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open FictionetSpec.Ip (toWire)
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile}

/-- The two polls that send leave the context of the interface. -/
theorem sends_context {before after : p.State} (call : PublicCall p before after) (sent : sends (shownBy call) = true) :
    after.ifaceState.cx = before.ifaceState.cx := by
  have kept := call.context_kept
  cases call <;> first | exact kept | cases sent

private theorem no_fragment {g : Program} {held : List (Nat × Nat)} {most : Nat} {f : List U8} (plain : AsksAnswer g held most f) :
    word f 6 % 16384 = 0 := by
  rcases plain with ⟨⟨_, _, _, _, _, whole, _⟩, _⟩ | ⟨⟨_, _, _, _, _, whole, _⟩, _⟩ | ⟨⟨_, _, _, _, _, whole, _⟩, _⟩ <;>
    rcases whole with zero | zero <;> rw [zero]

/-- **One poll.** Of the answers `owed`, and `more` to the packets `asks` that it read, `sent` went and `left` are owed after it: none
if the device refused no frame, and none before the first that it refused when the program has no socket. While any is left the frames of the
transports went in turns with the others. -/
theorem StillOwes.answered {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
    {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)}
    {g : Program} {most : Nat} {owed : List StackBoundary.Frame} {step : Step} (rest : StillOwes g most owed before m)
    (ordered : call.Ordered m next seen entries calls) (ran : RunStepOf call step) (sent : sends step.call = true) :
    let held := heldBy before.ifaceState.cx.asked false
    (∀ f ∈ owed, ∃ packet, PlainPacket held most packet ∧ OwedFor packet f) → owed.length + step.read.length ≤ 4 →
    (∀ f ∈ step.read, PlainEcho held most f ∨ (NoReceiver g held most f ∨ NoProtocol held most f) ∧
      ((g.got.map (·.2) ++ step.read).filter notEcho).length ≤ 10) →
    ∃ asks more sent left, AnswersTo g held step.now step.read asks more ∧ owed ++ more = sent ++ left ∧
      (step.wrote.filter isIcmp4 = sent.map fun f => toWire f.bytes) ∧ BareOwes left after.ifaceState.stack ∧
      (left = [] ∨ step.refused ≠ []) ∧
      (left = [] ∨ ∀ past, InTurns before.ifaceState.stack.own_last past →
        InTurns after.ifaceState.stack.own_last (past ++ step.wrote)) ∧
      (g.tcpRows = [] → g.udpRows = [] → (left = [] ∨ ∃ f, left.head? = some f ∧ f.bytes.length ∈ step.refused) ∧
        after.sockets.tcp.host.owed_len = 0#usize) := by
  intro held owes few plain
  have bare := rest.reached.lower.medium.trans rest.bare
  have along := frames_tell (lm := p.link) (im := p.ip) (tcp := p.tcp) (udp := p.udp)
  have begun := fun timestamp => (frames_tell_configure _).begun (timestamp := timestamp) rest.frames
  have old : ∀ f ∈ g.got.map (·.2), word f 6 % 16384 = 0 := List.forall_mem_map.mpr rest.whole
  obtain ⟨now, clock, at_, -⟩ := ran.shown.device
  rw [StackEffect.impl_now_eq] at clock
  cases Library.ok_inj clock
  have read := fun {rx tx} => run_lists (rx := rx) (tx := tx) ordered ran
  have said := ran.shown.said
  obtain ⟨-, _, _, order, native, -, wrote, refused⟩ := ran
  rw [wrote, refused]
  have loops {start : p.State} {next : PublicModel p} {clock : Int} {past} {all own} (rests : LinkAtRest start)
      (at_ : AnsweringAt g clock held most past all own start next) : PublicLoopState p true start :=
    ⟨⟨_, at_.reached, at_.synced, congrArg isIpMediumBool at_.bare.symm⟩, rests⟩
  have shown {all left : List StackBoundary.Frame} {asked : List (PublicDeviceCall p.D)} (sends : SendsOwed all asked left) :
      ∃ sent, all = sent ++ left ∧ (wroteIn asked).filter isIcmp4 = sent.map fun f => toWire f.bytes := by
    obtain ⟨sent, all, same⟩ := sends
    refine ⟨sent, all, ?_⟩
    have same := congrArg (List.map toWire) (show List.map RfcFormIpReading.ipWire _ = _ from same)
    simpa only [List.map_map, Function.comp_def, toWire_ipWire, List.map_id'] using same
  cases call
  case poll timestamp answer run =>
    obtain ⟨input, mid, changed, swept, prepared, loop, sweep, result, last, dev⟩ := (public_poll_run_iff ..).1 run
    obtain ⟨input', frames, writes, prepared', trace, -, events⟩ := ordered.valid.device
    cases Library.ok_inj (prepared'.symm.trans prepared)
    replace read := (read events).1
    obtain ⟨one, _, _, -, again⟩ := poll_before_egress_recorded prepared
    obtain ⟨frames', trace', there⟩ := before_egress_ip_along (bare ▸ along) (again []) (begun timestamp)
    obtain ⟨trace', _, list, first⟩ := trace'.entries 0#usize
    cases rx_frames_unique trace' trace
    cases list
    rw [at_, poll_clock rest.reached.lower.ready run prepared, read]
    rw [read] at plain
    rw [read, List.length_map] at few
    have packets : ∀ f ∈ frames, AsksAnswer g held most f.val := fun f member =>
      (plain _ (List.mem_map_of_mem member)).imp_right And.left
    obtain ⟨rests, asks, more, _, answers, at_⟩ := poll_answers prepared rest trace packets
      (fun f member other => ((plain _ (List.mem_map_of_mem member)).resolve_left other).2) few
    have isIp : input.isIp = true := by rw [(pollBeforeEgress_medium_and_isIp prepared).2.1, bare]; rfl
    rw [isIp] at loop
    obtain ⟨two, asked, second, again', left, sends, stays, none_, next, turns⟩ := at_.written loop rests there
      (List.forall_mem_append.mpr ⟨old, List.forall_mem_map.mpr fun f member => no_fragment (packets f member)⟩)
      (List.forall_mem_append.mpr ⟨owes, fun f here => by
        obtain ⟨packet, member, owed⟩ := IpLayerTop.forall₂_left_mem answers.answers.flip here
        obtain ⟨_, inside, rfl⟩ := List.mem_map.mp (List.mem_of_mem_filter (answers.sole.subset member))
        exact ⟨_, (packets _ inside).packet, owed⟩⟩)
    have whole := order.unique (show PublicCall.DeviceOrder (.poll timestamp answer after run) (one ++ two) from
      (public_poll_run_iff (recordingDevice p.driver) p.tcp p.udp (before.recorded []) (after.recorded (one ++ two)) ..).2
        ⟨input.recorded one, mid.recorded (one ++ two), changed, swept, again [], by rw [isIp]; simpa using again' one, sweep, result, last,
          congrArg (·, one ++ two) dev⟩)
    subst whole
    obtain ⟨-, writes, refusals⟩ := deviceLists_unique native (first.append (dev ▸ second))
    rw [writes, refusals, ← last]
    obtain ⟨sent, all, wrote⟩ := shown sends
    refine ⟨asks, more, sent, left, answers, all, ?_, stays, ?_, ?_, fun tcps udps => ⟨?_, (at_.rests tcps udps).spent
      (loops rests at_) (rest.reached.poll_entry_clock prepared) loop sweep⟩⟩
    · simpa [wroteIn, Function.comp_def] using wrote
    · simpa [refusedIn] using none_
    · simpa [wroteIn] using turns
    · simpa [refusedIn, RefusedNext] using next (at_.rests tcps udps)
  case pollEgress timestamp answer run =>
    obtain ⟨eff, timed, cfg, synced, isIp, entry, mid, changed, swept, egress⟩ := (standalone_egress_run_iff ..).1 run
    obtain ⟨_, _, writes, -, -, events⟩ := ordered.valid.device
    replace read : step.read = [] := (read (rx := []) events).1
    obtain ⟨rests, _, at_⟩ := egress_answers rest egress
    obtain ⟨there, -⟩ := egress_entry_keeps_ip_property (along.quiet _) egress.advance egress.routes egress.entered (begun timestamp)
    obtain rfl : isIp = true := Library.ok_inj (egress.medium.symm.trans (by rw [StackEffect.is_ip_medium_eq, at_.medium]))
    obtain ⟨two, asked, second, again, left, sends, stays, none_, next, turns⟩ := at_.written egress.loop rests there old owes
    have whole := order.unique (show PublicCall.DeviceOrder (.pollEgress timestamp answer after run) two from
      (standalone_egress_run_iff (recordingDevice p.driver) p.tcp p.udp (start := before.recorded []) (out := after.recorded two)).2
        ⟨eff, timed, cfg, synced, true, entry.recorded [], mid.recorded two, changed, swept,
          { egress with
            device := congrArg (·, []) egress.device
            loop := by simpa using again []
            final := by rw [egress.final] }⟩)
    subst whole
    obtain ⟨-, writes, refusals⟩ := deviceLists_unique native
      (show PublicDeviceOrder _ before.dev _ asked after.dev by rw [egress.final, ← egress.device]; exact second)
    rw [writes, refusals, read, egress.final]
    obtain ⟨sent, all, wrote⟩ := shown sends
    exact ⟨[], [], sent, left, ⟨.nil, .slnil, .slnil⟩, by simpa using all, wrote, stays, none_, turns, fun tcps udps =>
      ⟨next (at_.rests tcps udps), (at_.rests tcps udps).spent (loops rests at_) (rest.reached.standalone_entry_clock egress)
        egress.loop egress.sweep⟩⟩
  all_goals cases said ▸ sent

#print axioms StillOwes.answered

end StackAccept
