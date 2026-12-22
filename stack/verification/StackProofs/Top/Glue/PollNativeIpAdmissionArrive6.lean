import StackProofs.Top.Glue.PollNativeIpAdmissionArrive4
import StackProofs.Top.Glue.PollNativeIpAdmissionTaken6

/-! An IPv6 packet arrives, whole or in fragments: the book of owed messages goes on. An Echo
Reply goes from the address the request went to. The host tests that address first, and only
then settles the queue and moves its clock; the clock was moved before the test when the host
has IPv6 routes, so the answer of the test still holds when the reply is written. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue
open StackEffect.Tx (ipMem)
open StackDriven (ipMem_laws)
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {call : IpCallAt R MB} {host middle after : StackDifftest.StackHost R MB}
  {ip done : StackEffect.StackIp R MB}

/-- What the host's reading allows can be used in the proof of a step. -/
theorem IpOwedKept.withReads
    {checks : List IpOwedCheck}
    (kept : IpAdmissionReads (ipMem R MB) host (ipAdmissionView host) → IpOwedKept call host after checks) :
    IpOwedKept call host after checks :=
  fun book here time => kept here.reads book here time

/-- Every IPv6 address that the host sends from before, it sends from after. -/
def SendsStill6 (host after : StackDifftest.StackHost R MB) : Prop :=
  ∀ address, (ipAdmissionView host).sends6 address = true → (ipAdmissionView after).sends6 address = true

theorem routes6_none (none : host.routes6_len = 0#usize) : (ipAdmissionView host).routes6 = [] := by
  simp [ipAdmissionView, none]

theorem SendsStill6.of_settings
    (settings : (ipAdmissionView host).SameSettings .V6 (ipAdmissionView after))
    (clock : after.now = host.now ∨ (ipAdmissionView host).routes6 = []) : SendsStill6 host after := by
  intro address sends
  obtain ⟨any, addresses, routes, _⟩ := settings
  have holds (other : U128) : (ipAdmissionView after).holds6 other = (ipAdmissionView host).holds6 other := by
    rw [IpAdmissionView.holds6, IpAdmissionView.holds6, addresses]
  unfold IpAdmissionView.sends6 at sends ⊢
  rw [holds, ← any, ← routes, show (ipAdmissionView after).holds6 = (ipAdmissionView host).holds6 from funext holds]
  rcases clock with same | empty
  · rw [show (ipAdmissionView after).stored = (ipAdmissionView host).stored from same]; exact sends
  · rw [empty] at sends ⊢
    exact sends

/-- The clock `now` is not ahead of the host's, or the host has no IPv6 route whose time could
count: a step at `now`, which keeps the later clock, leaves the host's clock. -/
structure IpFresh6 (host : StackDifftest.StackHost R MB) (now : U64) : Prop where
  fresh : (ipAdmissionView host).routes6 = [] ∨ now.val ≤ host.now.val

/-- From `host` to `after` no address is lost to send from, the clock stays fresh, the IPv6
routes stay, and the clock stays when they count. -/
structure IpMoved6 (host after : StackDifftest.StackHost R MB) (now : U64) : Prop where
  still : SendsStill6 host after
  fresh : IpFresh6 after now
  routes : (ipAdmissionView after).routes6 = (ipAdmissionView host).routes6
  keeps : (ipAdmissionView host).routes6 = [] ∨ after.now = host.now

/-- `call_time` reads a time no later than the one asked. -/
theorem call_time_le {now called : U64} (cutting : fictionet_core.layer.call_time now = ok called) :
    called.val ≤ now.val := by
  rw [Machines.call_time_eq] at cutting
  rw [← Library.ok_inj cutting, Machines.callNow_val]; omega

theorem IpMoved6.refl {now : U64} (fresh : IpFresh6 host now) : IpMoved6 host host now :=
  ⟨fun _ sends => sends, fresh, rfl, .inr rfl⟩

theorem IpMoved6.trans {now : U64} (first : IpMoved6 host middle now) (second : IpMoved6 middle after now) :
    IpMoved6 host after now := by
  refine ⟨fun address sends => second.still address (first.still address sends), second.fresh,
    second.routes.trans first.routes, ?_⟩
  rcases first.keeps with none | same
  · exact .inl none
  · rcases second.keeps with none | again
    · exact .inl (first.routes.symm.trans none)
    · exact .inr (again.trans same)

/-- The clock set on a fresh host: it stays, or the host has no IPv6 route. -/
theorem IpMoved6.clock {now clock : U64} (fresh : IpFresh6 host now)
    (is : (ipAdmissionView host).routes6 = [] ∨ clock = host.now) :
    IpMoved6 host { host with now := clock } now := by
  rcases is with none | same
  · exact ⟨.of_settings ⟨rfl, rfl, rfl, rfl⟩ (.inr none), ⟨.inl none⟩, rfl, .inl none⟩
  · subst same
    exact .refl fresh

theorem IpMoved6.tick {now clock : U64} (fresh : IpFresh6 host now)
    (run : Host.tick (ipMem R MB) host now = ok (clock, after)) : IpMoved6 host after now := by
  unfold Host.tick at run
  obtain ⟨called, cutting, run⟩ := Library.bind_ok_inv run
  have below : called.val ≤ now.val := call_time_le cutting
  rcases branch_inv run with ⟨later, run⟩ | ⟨_, run⟩ <;> rw [← (Library.ok_pair_inj run).2]
  · refine .clock fresh (fresh.fresh.imp id fun early => ?_)
    have : host.now.val < called.val := later
    omega
  · exact .refl fresh

theorem IpMoved6.settle {now : U64} (fresh : IpFresh6 host now)
    (run : Host.settle_owed (ipMem R MB) host now = ok after) : IpMoved6 host after now := by
  have ringed (ring : _) : IpMoved6 host { host with icmp := ring } now :=
    ⟨fun _ sends => sends, ⟨fresh.fresh⟩, rfl, .inr rfl⟩
  unfold Host.settle_owed at run
  obtain ⟨⟨entries, _⟩, counted, run⟩ := Library.bind_ok_inv run
  have kept : entries = host.path_mtu_entries := by
    split at counted <;> exact (Library.ok_pair_inj counted).1.symm
  subst kept
  iterate 3 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, ring⟩, _, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  · obtain ⟨⟨_, _⟩, ticked, run⟩ := Library.bind_ok_inv run
    rw [← Library.ok_inj run]
    exact (ringed ring).trans (.tick (ringed ring).fresh ticked)
  · rw [← Library.ok_inj run]; exact ringed ring

/-- A packet's Echo Request goes to an address the host sends from. -/
def EchoOwn6 (host : StackDifftest.StackHost R MB) (packet : Slice U8) : Prop :=
  ∀ header, fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes packet = ok (.Ok header) →
    v6.multicast header.destination = ok false → (ipAdmissionView host).sends6 header.destination = true

theorem EchoOwn6.still {packet : Slice U8} (own : EchoOwn6 host packet) (moved : SendsStill6 host after) :
    EchoOwn6 after packet :=
  fun header parse unicast => moved _ (own header parse unicast)

/-- `v6::deliver`: an Echo is answered, the rest goes up or is dropped. -/
theorem IpOwedKept.deliver6 (cut : IpClocksCut call.clock) {now : U64} (time : call.clock now) (fresh : IpFresh6 host now)
    {entered : StackEffect.StackIp R MB} (enters : Entered6 call now entered) (mine : host = entered.host)
    {header : fictionet_proto_ip.ipv6.Packet} {link : fictionet_interface_packets.LinkCast}
    {packet : Slice U8} {group : Bool} {said : _} (op : call.op = .arrive (.Packet (.Ipv6 packet group)) said)
    (own : EchoOwn6 host packet)
    (parse : fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes packet = ok (.Ok header)) {answer : _}
    (run : v6.deliver (ipMem R MB) host now header link false packet = ok (answer, after)) :
    IpOwedKept call host after := by
  unfold v6.deliver at run
  split at run
  rename_i protocol at_ located
  swap
  · exact .last run (.refl _ _)
  swap
  · exact .last run (.refl _ _)
  swap
  · exact .last run (.refl _ _)
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  · exact .last run (.refl _ _)
  rcases branch_inv run with ⟨icmp, run⟩ | ⟨_, run⟩
  swap
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    exact .last run (.refl _ _)
  -- Only an Echo Request (ICMPv6 type 128) waits for room in the reply ring.
  obtain ⟨asks, asking, run⟩ := Library.bind_ok_inv run
  have reads : asks = true ↔ ∃ hlt : at_.val < packet.length, packet.val[at_.val] = 128#u8 := by
    split at asking
    · obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec packet at_ (by scalar_tac))
      simp only [hx, bind_ok, ok.injEq] at asking
      subst asking
      have hlt : at_.val < packet.length := by scalar_tac
      constructor
      · intro h; exact ⟨hlt, by rw [← hxv]; simpa using h⟩
      · rintro ⟨_, h128⟩; simp [hxv, h128]
    · have hge : ¬ at_.val < packet.length := by scalar_tac
      simp only [ok.injEq] at asking; subst asking
      simp [hge]
  have isIcmp : protocol = 58#u8 := by unfold v6.ICMP6 fictionet_proto_ip.ipv6.ICMPV6 at icmp; exact icmp
  have echo : EchoAsks6 packet ↔ asks = true := by
    rw [reads]
    constructor
    · rintro ⟨other, at', parsed, tail', h⟩
      cases Library.ok_inj (parse.symm.trans parsed)
      rw [located, isIcmp] at tail'; cases tail'
      exact h
    · intro h; exact ⟨header, at_, parse, by rw [located, isIcmp], h⟩
  have answered {settled start : StackDifftest.StackHost R MB} {clock : U64} (own : EchoOwn6 start packet)
      (settles : Settled (fun host => EchoAsks6 packet ∧ host.icmp.len >= host.icmp.count) host now settled)
      (ticked : Host.tick (ipMem R MB) settled now = ok (clock, start))
      (run : v6.icmp (ipMem R MB) start clock false packet = ok (answer, after)) : IpOwedKept call start after :=
    IpAdmissionMade.kept (writing := .echo6 clock false packet) ⟨rfl, ⟨now, entered, settled, enters, mine ▸ settles, ticked⟩, group, said, op⟩ ⟨_, run⟩ fun reads => made_v6_icmp_own ipMem_laws reads own run
  rcases branch_inv run with ⟨full, run⟩ | ⟨free, run⟩
  · obtain ⟨askT, ringFull⟩ : asks = true ∧ host.icmp.len >= host.icmp.count := by simpa using full
    obtain ⟨settled, settling, run⟩ := Library.bind_ok_inv run
    have moved := IpMoved6.settle fresh settling
    refine (IpOwedKept.settle (mine ▸ .arrive6 ⟨packet, group, said, op⟩ enters) cut time settling).trans ?_
    rcases branch_inv run with ⟨_, run⟩ | ⟨freed, run⟩
    · exact .last run (.refl _ _)
    obtain ⟨⟨clock, _⟩, ticked, run⟩ := Library.bind_ok_inv run
    exact (IpOwedQuiet.tick cut time ticked).kept.trans
      (answered (clock := clock) (own.still (moved.trans (.tick moved.fresh ticked)).still)
        (.inl ⟨⟨echo.2 askT, ringFull⟩, settling, fun h => freed h.2⟩) ticked run)
  · obtain ⟨⟨clock, _⟩, ticked, run⟩ := Library.bind_ok_inv run
    exact (IpOwedQuiet.tick cut time ticked).kept.trans (answered (clock := clock) (own.still (IpMoved6.tick fresh ticked).still)
      (.inr ⟨fun h => free (by simp [echo.1 h.1, h.2]), rfl⟩) ticked run)

/-- An IPv6 Parameter Problem, or none. -/
theorem IpOwedKept.parameter6 {now : U64} {link : fictionet_interface_packets.LinkCast} {packet : Slice U8}
    {problem : v6.Problem} (of : IpOwedWriting.Of call host (.parameter6 now link packet problem))
    (run : v6.parameter (ipMem R MB) host now link packet problem = ok after) : IpOwedKept call host after :=
  IpAdmissionMade.kept of run fun reads => made_v6_parameter ipMem_laws reads run

/-- The datagram that slot `slot` of `ip` completes goes to `destination`. -/
def WholeNamed6 (ip : StackEffect.StackIp R MB) (slot : Usize) (destination : U128) : Prop :=
  ∀ found unit back code joined whole header, reasm.Reassembly.slot (ipMem R MB) ip.reasm slot = ok found →
    reasm.Reassembly.unit_mut (ipMem R MB) ip.reasm slot = ok (unit, back) →
    fictionet_proto_ip.ipv6.rejoin unit found.field found.next code = ok (true, joined) →
    reasm.Reassembly.unit (ipMem R MB) (back joined) slot = ok whole →
    fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes
      whole = ok (.Ok header) → header.destination = destination

/-- `v6::reassembled`: the whole packet is held for its transport, or answered here. -/
theorem IpOwedKept.reassembled6 {now : U64} {slot : Usize} {destination : U128} (clocked : now = ip.host.now)
    (joins : ∀ cast packet, Unit6 ip.reasm slot cast packet → Joined6 call ip.host cast packet)
    (named : WholeNamed6 ip slot destination)
    (own : v6.multicast destination = ok false → (ipAdmissionView ip.host).sends6 destination = true) {answer : _}
    (run : v6.reassembled (ipMem R MB) ip now slot = ok (answer, done)) : IpOwedKept call ip.host done.host := by
  unfold v6.reassembled at run
  obtain ⟨found, finding, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨unit, back⟩, reading, run⟩ := Library.bind_ok_inv run
  obtain ⟨ecn, marking, run⟩ := Library.bind_ok_inv run
  obtain ⟨code, coding, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨whole, joined⟩, joining, run⟩ := Library.bind_ok_inv run
  cases whole with
  | false =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    exact .lastIp run (.refl _ _)
  | true =>
  obtain ⟨packet, packing, run⟩ := Library.bind_ok_inv run
  have joined6 : Joined6 call ip.host found.cast packet := joins _ _ ⟨found, unit, back, ecn, code, joined, finding, rfl,
    reading, marking, coding, joining, packing⟩
  obtain ⟨above, _, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    exact .lastIp run (.refl _ _)
  obtain ⟨decoded, parse, run⟩ := Library.bind_ok_inv run
  obtain ⟨other, answered, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  refine .lastIp run ?_
  change IpOwedKept call ip.host other
  have nothing (same : ok ip.host = ok other) : IpOwedKept call ip.host other := by
    rw [← Library.ok_inj same]; exact .refl _ _
  cases decoded with
  | Err refusal =>
    obtain ⟨problem, posing, answered⟩ := Library.bind_ok_inv answered
    cases problem with
    | none => exact nothing answered
    | some problem => exact .parameter6 ⟨.inr ⟨joined6, clocked⟩, refusal, parse, posing⟩ answered
  | Ok header =>
    have goes : header.destination = destination :=
      named found unit back code joined packet header finding reading joining packing parse
    dsimp only at answered
    split at answered
    · rename_i tail
      split at answered
      · refine IpAdmissionMade.kept (writing := .echoWhole6 header _ packet) ⟨⟨_, joined6⟩, parse, tail⟩ answered fun reads =>
          made_v6_echo_whole_own ipMem_laws reads ?_ answered
        rw [goes]; exact own
      · exact nothing answered
    all_goals exact nothing answered

end StackGlue.Poll
