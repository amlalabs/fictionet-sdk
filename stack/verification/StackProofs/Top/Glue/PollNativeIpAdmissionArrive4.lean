import StackProofs.Top.Glue.PollNativeIpAdmissionSettle
import StackProofs.Top.Glue.PollNativeIpAdmissionRedirected
import StackProofs.Top.Glue.PollNativeIpAdmissionReply4
import StackProofs.Top.Glue.PollNativeIpAdmissionReply6

/-! An IPv4 datagram arrives, whole or in fragments: the book of owed messages goes on. The end
of a reassembly, by its time or by a newer fragment, is here for both families. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue
open StackEffect.Tx (ipMem)
open StackDriven (ipMem_laws)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {call : IpCallAt R MB} {host after : StackDifftest.StackHost R MB} {ip done : StackEffect.StackIp R MB}

/-- An IPv4 Echo is answered, or not. -/
theorem IpOwedKept.echo4 {header : fictionet_proto_ip.ipv4.Header} {request : fictionet_proto_ip.icmp.Echo}
    {packet : Slice U8} (whole : Whole4 call host header packet)
    (run : v4.echo (ipMem R MB) host header request packet = ok after) : IpOwedKept call host after :=
  IpAdmissionMade.kept (writing := .echo4 header request packet) whole run fun reads => made_v4_echo ipMem_laws reads run

/-- Only the clock is set. -/
theorem IpOwedQuiet.clock (host : StackDifftest.StackHost R MB) {now : U64} (time : call.clock now) :
    IpOwedQuiet call host { host with now := now } :=
  .of_fields (.clock host time) (.inr time) (.inl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- The clock a tick answers is one of the call's. -/
theorem tick_clock (cut : IpClocksCut call.clock) {now clock : U64} (time : call.clock now) (here : call.clock host.now)
    (run : Host.tick (ipMem R MB) host now = ok (clock, after)) : call.clock clock := by
  unfold Host.tick at run
  obtain ⟨_, cutting, run⟩ := Library.bind_ok_inv run
  split at run <;> rw [← (Library.ok_pair_inj run).1]
  · exact cut _ time _ cutting
  · exact here

/-- The clock moves, and again to exactly `now` when the host has IPv4 routes. -/
theorem IpOwedKept.moved (cut : IpClocksCut call.clock) {now clock : U64} (time : call.clock now)
    {moved : StackDifftest.StackHost R MB} (ticked : Host.tick (ipMem R MB) host now = ok (clock, moved))
    (run : (if (moved.routes4_len != 0#usize) = true then Host.set_now (ipMem R MB) moved clock else ok moved) =
      ok after) : IpOwedKept call host after := by
  refine .timed fun here => (IpOwedQuiet.tick cut time ticked).kept.trans ?_
  split at run
  · exact (IpOwedQuiet.set_now cut (tick_clock cut time here ticked) run).kept
  · rw [← Library.ok_inj run]; exact .refl _ _

/-- A message that only moves the clock. -/
theorem IpOwedKept.clocked (cut : IpClocksCut call.clock) {now : U64} (time : call.clock now) {α : Type}
    {first answer : α}
    (run : (do
      let (clock, moved) ← Host.tick (ipMem R MB) host now
      if (moved.routes4_len != 0#usize) = true then do
        let other ← Host.set_now (ipMem R MB) moved clock
        ok (first, other)
      else ok (first, moved)) = ok (answer, after)) :
    IpOwedKept call host after := by
  obtain ⟨⟨_, _⟩, ticked, run⟩ := Library.bind_ok_inv run
  refine .timed fun here => (IpOwedQuiet.tick cut time ticked).kept.trans ?_
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  · obtain ⟨_, set, run⟩ := Library.bind_ok_inv run
    exact .last run (IpOwedQuiet.set_now cut (tick_clock cut time here ticked) set).kept
  · exact .last run (.refl _ _)

/-- `v4::icmp`: an Echo is answered, a Redirect is learned, an error goes up, the rest is
dropped. -/
theorem IpOwedKept.icmp4 (cut : IpClocksCut call.clock) {now : U64} (time : call.clock now) {arrived : v4.Arrived}
    {packet : Slice U8} {link : fictionet_interface_packets.LinkCast} {said : _}
    (op : call.op = .arrive (.Packet (.Ipv4 packet link)) said) {answer : _}
    (run : v4.icmp (ipMem R MB) host now arrived packet = ok (answer, after)) : IpOwedKept call host after := by
  have four : call.op.Datagram4 := ⟨packet, link, said, op⟩
  have settles : call.op.Settles := .inl four
  unfold v4.icmp at run
  obtain ⟨parsed, parsing, run⟩ := Library.bind_ok_inv run
  cases parsed with
  | none => exact .last run (.refl _ _)
  | some header =>
  obtain ⟨message, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨sum, _, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  · exact .clocked cut time run
  obtain ⟨kind, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨code, _, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
    swap
    · exact .clocked cut time run
    rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
    · obtain ⟨settled, settling, run⟩ := Library.bind_ok_inv run
      refine (IpOwedKept.settle settles cut time settling).trans ?_
      rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
      · exact .last run (.refl _ _)
      obtain ⟨⟨_, _⟩, ticked, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, moved, run⟩ := Library.bind_ok_inv run
      refine (IpOwedKept.moved cut time ticked moved).trans ?_
      iterate 6 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, made, run⟩ := Library.bind_ok_inv run
      exact .last run (.echo4 ⟨packet, link, said, op, .inl ⟨rfl, parsing⟩⟩ made)
    · obtain ⟨⟨_, _⟩, ticked, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, moved, run⟩ := Library.bind_ok_inv run
      refine (IpOwedKept.moved cut time ticked moved).trans ?_
      iterate 6 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, made, run⟩ := Library.bind_ok_inv run
      exact .last run (.echo4 ⟨packet, link, said, op, .inl ⟨rfl, parsing⟩⟩ made)
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  · rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
    · obtain ⟨settled, settling, run⟩ := Library.bind_ok_inv run
      refine (IpOwedKept.settle settles cut time settling).trans ?_
      rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
      · exact .last run (.refl _ _)
      obtain ⟨⟨_, _⟩, ticked, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, moved, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, learned, run⟩ := Library.bind_ok_inv run
      exact (IpOwedKept.moved cut time ticked moved).trans (.last run (.redirect four learned))
    · obtain ⟨⟨_, _⟩, ticked, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, moved, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, learned, run⟩ := Library.bind_ok_inv run
      exact (IpOwedKept.moved cut time ticked moved).trans (.last run (.redirect four learned))
  obtain ⟨⟨_, _⟩, ticked, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, moved, run⟩ := Library.bind_ok_inv run
  refine (IpOwedKept.moved cut time ticked moved).trans ?_
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  · exact .last run (.refl _ _)
  obtain ⟨above, _, run⟩ := Library.bind_ok_inv run
  cases above <;> exact .last run (.refl _ _)

/-- `Ip::end_slot`: a datagram that was not finished in time, with Time Exceeded when its
first fragment came. -/
theorem IpOwedKept.end_slot (cut : IpClocksCut call.clock) {now : U64} (time : call.clock now) {slot : Usize}
    (ending : ∀ clock, fictionet_core.layer.call_time now = ok clock → Expiring call ip.reasm slot clock)
    (run : Ip.end_slot (ipMem R MB) ip slot now = ok done) : IpOwedKept call ip.host done.host := by
  unfold Ip.end_slot at run
  obtain ⟨clock, cutting, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨host, told, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  rw [← Library.ok_inj run]
  refine (IpOwedQuiet.clock ip.host (cut _ time _ cutting)).kept.trans ?_
  split at told
  · split at told
    · exact IpAdmissionMade.kept (writing := .timedOut4 ip.reasm slot clock) (ending clock cutting) told
        fun reads => made_v4_timed_out ipMem_laws reads told
    · exact IpAdmissionMade.kept (writing := .timedOut6 ip.reasm slot clock) (ending clock cutting) told
        fun reads => made_v6_timed_out ipMem_laws reads told
  · rw [← Library.ok_inj told]; exact .refl _ _

/-- The key is that of the fragment the call was given. -/
def ArrivingKey (call : IpCallAt R MB) (key : reasm.Key) : Prop :=
  (∃ bytes link answer header, call.op = .arrive (.Packet (.Ipv4 bytes link)) answer ∧
      v4.taken_ingress bytes = ok (some header) ∧ key = key4 header) ∨
    ∃ bytes group answer header at_ fragment, call.op = .arrive (.Packet (.Ipv6 bytes group)) answer ∧
      fictionet_proto_ip.ipv6.decode
        fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes bytes = ok (.Ok header) ∧
      fictionet_proto_ip.ipv6.fragment_at bytes at_ = ok (some fragment) ∧ key = key6 header fragment

theorem IpOwedKept.expire_key (cut : IpClocksCut call.clock) {now : U64} (time : call.clock now) {key : reasm.Key}
    (mine : ip.reasm = call.before.reasm) (arriving : ArrivingKey call key)
    (run : Ip.expire_key (ipMem R MB) ip key now = ok done) : IpOwedKept call ip.host done.host := by
  unfold Ip.expire_key at run
  obtain ⟨slot, finding, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨active, run⟩ | ⟨_, run⟩
  · obtain ⟨over, asking, run⟩ := Library.bind_ok_inv run
    rcases branch_inv run with ⟨is, run⟩ | ⟨_, run⟩
    · rw [is] at asking
      exact .end_slot cut time (fun clock cutting => ⟨now, time, cutting, active, asking,
        .inl ⟨mine, key, finding, arriving⟩⟩) run
    · rw [← Library.ok_inj run]; exact .refl _ _
  · rw [← Library.ok_inj run]; exact .refl _ _

/-- `v4::reassembled`: the whole datagram is held for its transport, or answered here. -/
theorem IpOwedKept.reassembled4 {now : U64} {slot : Usize} {answer : _}
    (four : call.op.Datagram4)
    (whole : ∀ packet header, Unit4 ip.reasm slot packet → v4.taken packet = ok (some header) →
      Whole4 call ip.host header packet)
    (run : v4.reassembled (ipMem R MB) ip now slot = ok (answer, done)) : IpOwedKept call ip.host done.host := by
  unfold v4.reassembled at run
  obtain ⟨found, finding, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨unit, back⟩, reading, run⟩ := Library.bind_ok_inv run
  obtain ⟨octet, indexing, run⟩ := Library.bind_ok_inv run
  obtain ⟨code, coding, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨joins, joined⟩, joining, run⟩ := Library.bind_ok_inv run
  cases joins with
  | false =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    exact .lastIp run (.refl _ _)
  | true =>
  obtain ⟨packet, packing, run⟩ := Library.bind_ok_inv run
  have unit4 : Unit4 ip.reasm slot packet := ⟨found, unit, back, octet, code, joined, finding, reading, indexing, coding, joining, packing⟩
  obtain ⟨above, _, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    exact .lastIp run (.refl _ _)
  obtain ⟨parsed, parsing, run⟩ := Library.bind_ok_inv run
  obtain ⟨other, answered, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  refine .lastIp run ?_
  change IpOwedKept call ip.host other
  have nothing (same : ok ip.host = ok other) : IpOwedKept call ip.host other := by
    rw [← Library.ok_inj same]; exact .refl _ _
  cases parsed with
  | none => exact nothing answered
  | some header =>
  rcases branch_inv answered with ⟨_, answered⟩ | ⟨_, answered⟩
  swap
  · exact nothing answered
  obtain ⟨cast, _, answered⟩ := Library.bind_ok_inv answered
  obtain ⟨_, _, answered⟩ := Library.bind_ok_inv answered
  rcases branch_inv answered with ⟨_, answered⟩ | ⟨_, answered⟩
  · exact nothing answered
  obtain ⟨message, _, answered⟩ := Library.bind_ok_inv answered
  obtain ⟨_, _, answered⟩ := Library.bind_ok_inv answered
  rcases branch_inv answered with ⟨_, answered⟩ | ⟨_, answered⟩
  swap
  · exact nothing answered
  iterate 3 obtain ⟨_, _, answered⟩ := Library.bind_ok_inv answered
  rcases branch_inv answered with ⟨_, answered⟩ | ⟨_, answered⟩
  · iterate 6 obtain ⟨_, _, answered⟩ := Library.bind_ok_inv answered
    exact .echo4 (whole packet header unit4 parsing) answered
  rcases branch_inv answered with ⟨_, answered⟩ | ⟨_, answered⟩
  · exact .redirect four answered
  · exact nothing answered

/-- `v4::fragment`, from the IP layer the call found. -/
theorem IpOwedKept.fragment4 (cut : IpClocksCut call.clock) {now : U64}
    (asked : fictionet_core.layer.call_time call.now = ok now) (mine : ip = call.before)
    {link : fictionet_interface_packets.LinkCast} {packet : Slice U8} {said : _}
    (op : call.op = .arrive (.Packet (.Ipv4 packet link)) said) {answer : _}
    (run : v4.fragment (ipMem R MB) ip now link packet = ok (answer, done)) : IpOwedKept call ip.host done.host := by
  have time : call.clock now := cut _ (.inl rfl) _ asked
  refine .timed fun start_ => ?_
  unfold v4.fragment at run
  obtain ⟨parsed, parsing, run⟩ := Library.bind_ok_inv run
  cases parsed with
  | none => exact .lastIp run (.refl _ _)
  | some header =>
  obtain ⟨_, casting, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj casting
  obtain ⟨start, starting, run⟩ := Library.bind_ok_inv run
  obtain ⟨data, slicing, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  · exact .lastIp run (.refl _ _)
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  · exact .lastIp run (.refl _ _)
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  · exact .lastIp run (.refl _ _)
  obtain ⟨clock, choice, run⟩ := Library.bind_ok_inv run
  have first : call.clock clock := by
    rcases branch_inv choice with ⟨_, same⟩ | ⟨_, same⟩ <;> rw [← Library.ok_inj same]
    · exact time
    · exact start_
  obtain ⟨stop, stopping, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, sourcing, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj sourcing
  obtain ⟨_, going, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj going
  obtain ⟨_, naming, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj naming
  obtain ⟨expired, expiring, run⟩ := Library.bind_ok_inv run
  refine (IpOwedKept.expire_key cut first (by rw [mine])
    (.inl ⟨packet, link, said, header, op, parsing, rfl⟩) expiring).trans ?_
  obtain ⟨⟨slot, opened⟩, opening, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨some_, run⟩
  · exact .lastIp run (.refl _ _)
  have moved := (IpOwedQuiet.clock (call := call) expired.host first).kept
  obtain ⟨⟨ends, ended⟩, ending, run⟩ := Library.bind_ok_inv run
  cases ends with
  | false =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    exact .lastIp run moved
  | true =>
  rcases branch_inv run with ⟨_, run⟩ | ⟨no, run⟩
  swap
  · exact (no rfl).elim
  obtain ⟨_, coding, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj coding
  obtain ⟨⟨marks, marked⟩, marking, run⟩ := Library.bind_ok_inv run
  cases marks with
  | false =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    exact .lastIp run moved
  | true =>
  rcases branch_inv run with ⟨_, run⟩ | ⟨no, run⟩
  swap
  · exact (no rfl).elim
  obtain ⟨⟨fits, placed⟩, placing, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, overlaps, run⟩ := Library.bind_ok_inv run
  cases fits with
  | Overlap =>
    cases Library.ok_inj overlaps
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    exact .lastIp run moved
  | In =>
  cases Library.ok_inj overlaps
  rcases branch_inv run with ⟨no, run⟩ | ⟨_, run⟩
  · cases no
  -- The last step, once the headers are kept.
  have finish {kept : StackReasm R MB} (keeping : keepHeaders4 placed slot start packet data link header = ok kept)
      (run : (do
        let whole ← reasm.Reassembly.complete (ipMem R MB) kept slot
        if whole = true then
          v4.reassembled (ipMem R MB)
            { expired with host := { expired.host with now := clock }, reasm := kept } clock slot
        else
          ok (fictionet_core.layer.Arrival.Done,
            { expired with host := { expired.host with now := clock }, reasm := kept })) =
          ok (answer, done)) : IpOwedKept call expired.host done.host := by
    obtain ⟨completes, completing, run⟩ := Library.bind_ok_inv run
    cases completes with
    | false => exact .lastIp run moved
    | true =>
    refine moved.trans (.reassembled4 (now := clock) ⟨packet, link, said, op⟩ (fun unit inner unit4 taken =>
      ⟨packet, link, said, op, .inr ⟨now, _, slot, asked, ⟨header, expired, opened, ended, marked, placed, kept, clock,
        start, stop, data, parsing, starting, slicing, stopping, by rw [← mine]; exact choice,
        by rw [← mine]; exact expiring, opening, some_, ending, marking, placing, keeping, completing, rfl⟩,
        unit4, taken, rfl⟩⟩) run)
  rcases branch_inv run with ⟨zero, run⟩ | ⟨later, run⟩
  swap
  · exact finish (by rw [keepHeaders4, ite_eq_right later]) run
  obtain ⟨slots, reading, run⟩ := Library.bind_ok_inv run
  obtain ⟨old, indexing, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨empty, run⟩ | ⟨filled, run⟩
  swap
  · exact finish (by
      rw [keepHeaders4, ite_eq_left zero, reading, bind_ok, indexing, bind_ok, ite_eq_right filled]) run
  obtain ⟨headers, cutting, run⟩ := Library.bind_ok_inv run
  obtain ⟨held, keeping, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨places, back⟩, opened_, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨gathering, put⟩, pointing, run⟩ := Library.bind_ok_inv run
  obtain ⟨length, measuring, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨quote, unquote⟩, quoting, run⟩ := Library.bind_ok_inv run
  obtain ⟨octets, copying, run⟩ := Library.bind_ok_inv run
  obtain ⟨copied, copied_, run⟩ := Library.bind_ok_inv run
  refine finish ?_ run
  rw [keepHeaders4, ite_eq_left zero, reading, bind_ok, indexing, bind_ok, ite_eq_left empty, cutting, bind_ok,
    keeping, bind_ok, opened_, bind_ok]
  simp only [Std.uncurry_apply_pair]
  rw [pointing, bind_ok]
  simp only [Std.uncurry_apply_pair]
  rw [measuring, bind_ok, quoting, bind_ok]
  simp only [Std.uncurry_apply_pair]
  rw [copying, bind_ok, copied_, bind_ok]

/-- `v4::arrive`, for any octets, from the IP layer the call found. -/
theorem IpOwedKept.arrive4 (cut : IpClocksCut call.clock) {now : U64}
    (asked : fictionet_core.layer.call_time call.now = ok now) (mine : ip = call.before)
    {link : fictionet_interface_packets.LinkCast} {packet : Slice U8} {said : _}
    (op : call.op = .arrive (.Packet (.Ipv4 packet link)) said) {answer : _}
    (run : v4.arrive (ipMem R MB) ip now link packet = ok (answer, done)) : IpOwedKept call ip.host done.host := by
  have time : call.clock now := cut _ (.inl rfl) _ asked
  unfold v4.arrive at run
  obtain ⟨parsed, _, run⟩ := Library.bind_ok_inv run
  cases parsed with
  | none => exact .lastIp run (.refl _ _)
  | some header =>
  obtain ⟨cast, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  · obtain ⟨⟨state, _⟩, stating, run⟩ := Library.bind_ok_inv run
    have same : { ip.host with acquiring4 := state } = ip.host := by
      have kept : ip.host.acquiring4 = state := by
        split at stating <;> rename_i is <;> rw [is] <;> exact (Library.ok_pair_inj stating).1
      rw [← kept]
    rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      exact .lastIp run (by change IpOwedKept call ip.host { ip.host with acquiring4 := state }; rw [same]; exact .refl _ _)
    · exact .lastIp run (by change IpOwedKept call ip.host { ip.host with acquiring4 := state }; rw [same]; exact .refl _ _)
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  · exact .fragment4 cut asked mine op run
  obtain ⟨⟨_, other⟩, delivered, run⟩ := Library.bind_ok_inv run
  refine .lastIp run ?_
  change IpOwedKept call ip.host other
  unfold v4.deliver at delivered
  rcases branch_inv delivered with ⟨_, delivered⟩ | ⟨_, delivered⟩
  · exact .icmp4 cut time op delivered
  iterate 2 obtain ⟨_, _, delivered⟩ := Library.bind_ok_inv delivered
  exact .last delivered (.refl _ _)

end StackGlue.Poll
