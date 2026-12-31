import IpLayer.Top.Inside.Sender
import StackProofs.Effect.Iface.AddressingRead
import StackProofs.Top.Accept.DeviceClock
import StackProofs.Top.Accept.MessagesCounted
import StackProofs.Top.Accept.MessagesHop
import StackProofs.Top.Accept.MessagesPrefix
import StackProofs.Top.Accept.OwedMessages

/-! # The polls that send answer plain packets

`CallShows.messages` for one call of a program: `messages_answered`, from a state in which the last poll left nothing to
do (`Rested`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open FictionetSpec.Ip IpLayerTop
open RfcFormIpReading (ipWire)
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile}

private theorem Answers4.returns {packet f : List U8} (answers : Answers4 packet f) (whole : 20 ≤ packet.length) :
    Returns4 packet f ∧ 20 ≤ f.length := by
  unfold Answers4 at answers
  split at answers
  · obtain ⟨returns, -, length, -⟩ := answers
    exact ⟨returns, length ▸ whole⟩
  · obtain ⟨returns, -, -, -, -, -, quoted, -⟩ := answers
    exact ⟨returns, by omega⟩

/-- An answer to a neighbour goes to a neighbour. -/
private theorem PlainPacket.goes_back {state : p.State} {m : PublicModel p} (reached : PublicReached p state m) {most : Nat}
    {packet b : List U8} {f : StackBoundary.Frame}
    (plain : PlainPacket (netsOf (ipAdmissionView state.ifaceState.stack.ip.host).addresses4) most packet)
    (answers : Returns4 packet b ∧ 20 ≤ b.length) (bytes : f.bytes = ipWire b) : ToNeighbour state.ifaceState.stack.ip.host f := by
  obtain ⟨⟨version, -, -, -, -, -, -, back, -⟩, whole⟩ := answers
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, other, ⟨_, held, shares⟩, -⟩ := plain
  obtain ⟨c, member, rfl⟩ := List.mem_map.mp held
  obtain ⟨_, _, _, _, _, _, ip⟩ := reached.ipRel.1
  have size : c.«prefix».val ≤ 32 := Nat.le_of_not_lt fun long =>
    (addr4Ok_iff _ _).mp (ip.inv.cfgOk.addrs4_ok c (ip.inv.reading.2.2.1 ▸ member)) (.inl long)
  refine ⟨wordAt packet 12, ?_, fun ⟨e, there, same⟩ => other ?_, List.any_eq_true.mpr ⟨c, member, decide_eq_true ?_⟩⟩
  · rw [wordAt_val, ← back, ← (addresses_wire whole).2, ← bytes]
    exact aimOf_four (octets := f.bytes) (by rw [bytes, byteAt_ipWire, version])
  · exact List.mem_map.mpr ⟨_, List.mem_map_of_mem there, same.trans (wordAt_val _ _)⟩
  · exact (same_network4_iff _ _ _ size).mpr (shares.symm.trans (congrArg (· / _) (wordAt_val packet 12).symm))

/-- The egress loop writes the answers that IP owes when it starts. -/
private theorem AnsweringAt.written {g : Program} {clock : Int} {held : List (Nat × Nat)} {most : Nat}
    {past asked : List (List U8)} {owed : List StackBoundary.Frame} {mid out : p.State} {m : PublicModel p}
    {now : time.Instant} {udpEmpty before changed : Bool} (at_ : AnsweringAt g clock held most past owed mid m)
    (run : EgressLoopRun p.driver now p.tcp p.udp true udpEmpty mid out before changed)
    (tells : FramesTell past mid.ifaceState.stack.ip) (whole : ∀ f ∈ past, word f 6 % 16384 = 0)
    (answers : List.Forall₂ OwedFor asked owed) (plain : ∀ f ∈ asked, PlainPacket held most f) :
    ∃ entries calls, PublicDeviceOrder p.driver mid.dev entries calls out.dev ∧
      (∀ l, EgressLoopRun (recordingDevice p.driver) now p.tcp p.udp true udpEmpty (mid.recorded l)
        (out.recorded (l ++ entries)) before changed) ∧
      Replies (· ∈ refusedIn calls) false asked ((wroteIn calls).filter isIcmp4) := by
  obtain ⟨-, waits⟩ := tells whole
  obtain ⟨_, _, _, _, _, _, ip⟩ := at_.reached.lower.lower.ip
  have icmp : ∀ f ∈ owed, byteAt f.bytes 0 / 16 = 4 ∧ byteAt f.bytes 9 = 1 ∧ f.nextHop.length = 4 := by
    intro f here
    obtain ⟨packet, member, answer, hop⟩ := forall₂_left_mem answers.flip here
    obtain ⟨⟨version, -, -, -, protocol, -⟩, -⟩ := (answer _ (ipWire_toWire _).symm).returns (plain packet member).2.2.2.1
    rw [← ipWire_toWire f.bytes, byteAt_ipWire, byteAt_ipWire, version, protocol]
    exact ⟨rfl, rfl, hop⟩
  have goes : ∀ f ∈ owed, ToNeighbour mid.ifaceState.stack.ip.host f := by
    intro f here
    obtain ⟨packet, member, answer, -⟩ := forall₂_left_mem answers.flip here
    have asks := plain packet member
    exact PlainPacket.goes_back at_.reached (at_.answering.nets.symm ▸ asks)
      ((answer _ (ipWire_toWire _).symm).returns asks.2.2.2.1) (ipWire_toWire _).symm
  obtain ⟨entries, calls, order, again, k, -, wrote, all⟩ :=
    owed_messages_written run at_.reached at_.synced at_.medium ip (PublicReached.closed4 at_.reached at_.bare at_.came whole ip)
        waits
      at_.silent at_.answering.owes at_.answering.quiet icmp goes
  have sent : (wroteIn calls).filter isIcmp4 = (owed.map fun f => toWire f.bytes).take k := by
    have same := congrArg (List.map toWire) (show List.map ipWire _ = _ from wrote)
    simpa only [List.map_map, Function.comp_def, toWire_ipWire, List.map_id', List.map_take] using same
  refine ⟨entries, calls, order, again, .of_prefix (List.forall₂_map_right_iff.mpr
    (answers.imp fun _ _ one => one.1 _ (ipWire_toWire _).symm)) ?_⟩
  rcases all with rfl | ⟨f, first, refused⟩
  · exact .inl (sent.trans (List.take_of_length_le (by simp)))
  · obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp first
    exact .inr ⟨k, by simpa using inside, sent, by simpa [← ipWire_length, ipWire_toWire] using refused⟩

/-- The two polls that send leave the context of the interface. -/
private theorem sends_context {before after : p.State} (call : PublicCall p before after) (sent : sends (shownBy call) = true) :
    after.ifaceState.cx = before.ifaceState.cx := by
  have kept := call.context_kept
  cases call <;> first | exact kept | cases sent

private theorem no_fragment {g : Program} {held : List (Nat × Nat)} {most : Nat} {f : List U8} (plain : AsksAnswer g held most f) :
    word f 6 % 16384 = 0 := by
  rcases plain with ⟨⟨_, _, _, _, _, whole, _⟩, _⟩ | ⟨⟨_, _, _, _, _, whole, _⟩, _⟩ | ⟨⟨_, _, _, _, _, whole, _⟩, _⟩ <;>
    rcases whole with zero | zero <;> rw [zero]

/-- **`CallShows.messages` for one call.** -/
theorem messages_answered {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
    {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)}
    {s : Settings} {g : Program} {step : Step} (ordered : call.Ordered m next seen entries calls) (ran : RunStepOf call step)
    (rests : s.medium = .Ip → g.idle = true → (∀ f ∈ g.got, word f.2 6 % 16384 = 0) →
      Rested g (min g.limit.val s.mtu.val) before m)
    (sent : sends step.call = true) : MessagesAnswered s g step := by
  unfold MessagesAnswered
  intro held most ip idle _ _ whole few plain
  have rest := rests ip idle whole
  have bare := rest.reached.lower.medium.trans rest.bare
  have along := frames_tell (lm := p.link) (im := p.ip) (tcp := p.tcp) (udp := p.udp)
  have begun := fun timestamp => (frames_tell_configure _).begun (timestamp := timestamp) rest.frames
  have old : ∀ f ∈ g.got.map (·.2), word f 6 % 16384 = 0 := List.forall_mem_map.mpr whole
  obtain ⟨now, clock, at_, -⟩ := ran.shown.device
  rw [StackEffect.impl_now_eq] at clock
  cases Library.ok_inj clock
  have same : held = heldBy before.ifaceState.cx.addressing false := by
    have shown := ran.shown.addressing
    rw [StackEffect.addressing_eq] at shown
    rw [show held = heldBy step.addressing false from rfl, ← Library.ok_inj shown]
    exact congrArg (fun cx : iface.context.Context => heldBy cx.addressing false) (sends_context call (ran.shown.said ▸ sent))
  have read := fun {rx tx} => run_lists (rx := rx) (tx := tx) ordered ran
  have said := ran.shown.said
  obtain ⟨-, _, _, order, native, -, wrote, refused⟩ := ran
  rw [wrote, refused]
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
    rw [at_, poll_clock rest.reached.lower.ready run prepared, read, same]
    rw [read, same] at plain
    rw [read, List.length_map] at few
    have packets : ∀ f ∈ frames, AsksAnswer g (heldBy before.ifaceState.cx.addressing false) most f.val := fun f member =>
      (plain _ (List.mem_map_of_mem member)).imp_right And.left
    obtain ⟨asked, owed, _, answers, at_⟩ := poll_answers prepared rest trace packets
      (fun f member other => ((plain _ (List.mem_map_of_mem member)).resolve_left other).2) few
    have isIp : input.isIp = true := by rw [(pollBeforeEgress_medium_and_isIp prepared).2.1, bare]; rfl
    rw [isIp] at loop
    obtain ⟨two, more, second, again', replies⟩ := at_.written loop there
      (List.forall_mem_append.mpr ⟨old, List.forall_mem_map.mpr fun f member => no_fragment (packets f member)⟩) answers.answers
      fun f member => by
        obtain ⟨_, inside, rfl⟩ := List.mem_map.mp (List.mem_of_mem_filter (answers.sole.subset member))
        exact (packets _ inside).packet
    have whole := order.unique (show PublicCall.DeviceOrder (.poll timestamp answer after run) (one ++ two) from
      (public_poll_run_iff (recordingDevice p.driver) p.tcp p.udp (before.recorded []) (after.recorded (one ++ two)) ..).2
        ⟨input.recorded one, mid.recorded (one ++ two), changed, swept, again [], by rw [isIp]; simpa using again' one, sweep, result, last,
          congrArg (·, one ++ two) dev⟩)
    subst whole
    obtain ⟨-, writes, refusals⟩ := deviceLists_unique native (first.append (dev ▸ second))
    rw [writes, refusals]
    exact ⟨asked, answers.all, answers.sole, by simpa [wroteIn, refusedIn, Function.comp_def] using replies⟩
  case pollEgress timestamp answer run =>
    obtain ⟨eff, timed, cfg, synced, isIp, entry, mid, changed, swept, egress⟩ := (standalone_egress_run_iff ..).1 run
    obtain ⟨_, _, writes, -, -, events⟩ := ordered.valid.device
    replace read : step.read = [] := (read (rx := []) events).1
    obtain ⟨_, at_⟩ := egress_answers rest egress
    obtain ⟨there, -⟩ := egress_entry_keeps_ip_property (along.quiet _) egress.advance egress.routes egress.entered (begun timestamp)
    obtain rfl : isIp = true := Library.ok_inj (egress.medium.symm.trans (by rw [StackEffect.is_ip_medium_eq, at_.medium]))
    obtain ⟨two, more, second, again, replies⟩ := at_.written egress.loop there old .nil nofun
    have whole := order.unique (show PublicCall.DeviceOrder (.pollEgress timestamp answer after run) two from
      (standalone_egress_run_iff (recordingDevice p.driver) p.tcp p.udp (start := before.recorded []) (out := after.recorded two)).2
        ⟨eff, timed, cfg, synced, true, entry.recorded [], mid.recorded two, changed, swept,
          { egress with
            device := congrArg (·, []) egress.device
            loop := by simpa using again []
            final := by rw [egress.final] }⟩)
    subst whole
    obtain ⟨-, writes, refusals⟩ := deviceLists_unique native
      (show PublicDeviceOrder _ before.dev _ more after.dev by rw [egress.final, ← egress.device]; exact second)
    rw [writes, refusals, read]
    exact ⟨[], .slnil, .slnil, replies⟩
  all_goals cases said ▸ sent

#print axioms messages_answered

end StackAccept
