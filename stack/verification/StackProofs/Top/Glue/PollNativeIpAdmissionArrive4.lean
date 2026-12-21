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
theorem IpOwedQuiet.clock (op : call.op.Settles) (host : StackDifftest.StackHost R MB) {now : U64} (time : call.clock now) :
    IpOwedQuiet call host { host with now := now } :=
  .of_fields (.clock op host time) (.inr time) (.inl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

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

/-- `v4::icmp`, for a message that is no Redirect: an Echo is answered, an error goes up, the rest
is dropped. -/
theorem IpOwedKept.icmp4 (cut : IpClocksCut call.clock) {now : U64} {entry : StackEffect.StackIp R MB}
    (enters : Entered4 call now entry) (mine : host = entry.host)
    {arrived : v4.Arrived} {packet : Slice U8} {link : fictionet_interface_packets.LinkCast} {said : _}
    (op : call.op = .arrive (.Packet (.Ipv4 packet link)) said)
    (never : ∀ header message ready, v4.taken_ingress packet = ok (some header) →
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) packet
        { start := header.header_len, «end» := header.total_len } = ok message → 8 ≤ message.length →
      fictionet_codec.checksum.internet message = ok 0#u16 → Slice.index_usize message 0#usize = ok 5#u8 →
      ReadyRedirect4 call ready → False) {answer : _}
    (run : v4.icmp (ipMem R MB) host now arrived packet = ok (answer, after)) : IpOwedKept call host after := by
  have time : call.clock now := cut _ (.inl rfl) _ enters.1
  have place : Settling call host now := mine ▸ .arrive4 ⟨packet, link, said, op⟩ enters
  have ready {full : StackDifftest.StackHost R MB → Prop} {start settled moved ready : StackDifftest.StackHost R MB}
      {clock : U64} (_ : start = host) (settles : Settled full start now settled)
      (ticked : Host.tick (ipMem R MB) settled now = ok (clock, moved))
      (moving : (if (moved.routes4_len != 0#usize) = true then Host.set_now (ipMem R MB) moved clock else ok moved) =
        ok ready) : ReadyAt4 full call ready := by
    subst start; subst mine
    exact ⟨now, entry, settled, enters, settles, clock, moved, ticked, moving⟩
  unfold v4.icmp at run
  obtain ⟨parsed, parsing, run⟩ := Library.bind_ok_inv run
  cases parsed with
  | none => exact .last run (.refl _ _)
  | some header =>
  obtain ⟨message, slicing, run⟩ := Library.bind_ok_inv run
  obtain ⟨sum, summing, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨whole, run⟩
  · exact .clocked cut time run
  obtain ⟨long, zero⟩ : 8 ≤ message.length ∧ sum = 0#u16 := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_or, not_not] at whole
    exact ⟨by have := whole.1; scalar_tac, whole.2⟩
  rw [zero] at summing
  obtain ⟨kind, kinding, run⟩ := Library.bind_ok_inv run
  obtain ⟨code, _, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
    swap
    · exact .clocked cut time run
    rcases branch_inv run with ⟨full, run⟩ | ⟨free, run⟩
    · obtain ⟨settled, settling, run⟩ := Library.bind_ok_inv run
      refine (IpOwedKept.settle place cut time settling).trans ?_
      rcases branch_inv run with ⟨_, run⟩ | ⟨freed, run⟩
      · exact .last run (.refl _ _)
      obtain ⟨⟨_, _⟩, ticked, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, moved, run⟩ := Library.bind_ok_inv run
      refine (IpOwedKept.moved cut time ticked moved).trans ?_
      iterate 6 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, made, run⟩ := Library.bind_ok_inv run
      exact .last run (.echo4 ⟨packet, link, said, op, .inl ⟨rfl, parsing, ready rfl (.inl ⟨full, settling, freed⟩) ticked moved⟩⟩ made)
    · obtain ⟨⟨_, _⟩, ticked, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, moved, run⟩ := Library.bind_ok_inv run
      refine (IpOwedKept.moved cut time ticked moved).trans ?_
      iterate 6 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, made, run⟩ := Library.bind_ok_inv run
      exact .last run (.echo4 ⟨packet, link, said, op, .inl ⟨rfl, parsing, ready rfl (.inr ⟨free, rfl⟩) ticked moved⟩⟩ made)
  rcases branch_inv run with ⟨five, run⟩ | ⟨_, run⟩
  · rw [five] at kinding
    rcases branch_inv run with ⟨full, run⟩ | ⟨free, run⟩
    · obtain ⟨settled, settling, run⟩ := Library.bind_ok_inv run
      refine (IpOwedKept.settle place cut time settling).trans ?_
      rcases branch_inv run with ⟨_, run⟩ | ⟨freed, run⟩
      · exact .last run (.refl _ _)
      obtain ⟨⟨_, _⟩, ticked, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, moved, run⟩ := Library.bind_ok_inv run
      exact (never _ _ _ parsing slicing long summing kinding
        (ready rfl (.inl ⟨full, settling, freed⟩) ticked moved)).elim
    · obtain ⟨⟨_, _⟩, ticked, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, moved, run⟩ := Library.bind_ok_inv run
      exact (never _ _ _ parsing slicing long summing kinding (ready rfl (.inr ⟨free, rfl⟩) ticked moved)).elim
  obtain ⟨⟨_, _⟩, ticked, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, moved, run⟩ := Library.bind_ok_inv run
  refine (IpOwedKept.moved cut time ticked moved).trans ?_
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  · exact .last run (.refl _ _)
  obtain ⟨above, _, run⟩ := Library.bind_ok_inv run
  cases above <;> exact .last run (.refl _ _)

/-- `Ip::end_slot`: a datagram that was not finished in time, with Time Exceeded when its
first fragment came. -/
theorem IpOwedKept.end_slot (op : call.op.Settles) (cut : IpClocksCut call.clock) {now : U64} (time : call.clock now) {slot : Usize}
    (ending : ∀ clock moved, fictionet_core.layer.call_time now = ok clock →
      (if clock > ip.host.now then ok clock else ok ip.host.now) = ok moved →
      Expiring call { ip.host with now := moved } ip.reasm slot clock)
    (run : Ip.end_slot (ipMem R MB) ip slot now = ok done) : IpOwedKept call ip.host done.host := by
  unfold Ip.end_slot at run
  obtain ⟨clock, cutting, run⟩ := Library.bind_ok_inv run
  obtain ⟨moved, keeps, run⟩ := Library.bind_ok_inv run
  have later : IpOwedKept call ip.host { ip.host with now := moved } := by
    split at keeps
    · cases Library.ok_inj keeps
      exact (IpOwedQuiet.clock op ip.host (cut _ time _ cutting)).kept
    · cases Library.ok_inj keeps
      exact .refl _ _
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨host, told, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  rw [← Library.ok_inj run]
  refine later.trans ?_
  split at told
  · split at told
    · exact IpAdmissionMade.kept (writing := .timedOut4 ip.reasm slot clock) (ending clock moved cutting keeps) told
        fun reads => made_v4_timed_out ipMem_laws reads told
    · exact IpAdmissionMade.kept (writing := .timedOut6 ip.reasm slot clock) (ending clock moved cutting keeps) told
        fun reads => made_v6_timed_out ipMem_laws reads told
  · rw [← Library.ok_inj told]; exact .refl _ _

/-- The slot of `key` ends when its time is over. -/
theorem IpOwedKept.expire_key (op : call.op.Settles) (cut : IpClocksCut call.clock) {now : U64}
    (time : call.clock now) {key : reasm.Key}
    (ending : ∀ slot clock moved, reasm.Reassembly.find (ipMem R MB) ip.reasm key = ok slot → slot < ip.reasm.count →
      reasm.Reassembly.expired (ipMem R MB) ip.reasm slot now = ok true →
      fictionet_core.layer.call_time now = ok clock →
      (if clock > ip.host.now then ok clock else ok ip.host.now) = ok moved →
      Expiring call { ip.host with now := moved } ip.reasm slot clock)
    (run : Ip.expire_key (ipMem R MB) ip key now = ok done) : IpOwedKept call ip.host done.host := by
  unfold Ip.expire_key at run
  obtain ⟨slot, finding, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨active, run⟩ | ⟨_, run⟩
  · obtain ⟨over, asking, run⟩ := Library.bind_ok_inv run
    rcases branch_inv run with ⟨is, run⟩ | ⟨_, run⟩
    · rw [is] at asking
      exact .end_slot op cut time (fun clock moved cutting keeps => ending slot clock moved finding active asking cutting keeps) run
    · rw [← Library.ok_inj run]; exact .refl _ _
  · rw [← Library.ok_inj run]; exact .refl _ _

/-- `v4::reassembled`: the whole datagram is held for its transport, or answered here. -/
theorem IpOwedKept.reassembled4 {now : U64} {slot : Usize} {answer : _}
    (never : ∀ found unit header cast message, reasm.Reassembly.slot (ipMem R MB) ip.reasm slot = ok found →
      Unit4 ip.reasm slot unit → v4.held (ipMem R MB) ip.host found.cast unit = ok none →
      v4.taken unit = ok (some header) →
      v4.Host.addressed4 (ipMem R MB) ip.host header.source header.destination found.cast = ok cast → cast ≠ .Not →
      Message4 header unit message → Slice.index_usize message 0#usize = ok 5#u8 → False)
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
  obtain ⟨above, holding, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨untaken, run⟩
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    exact .lastIp run (.refl _ _)
  replace untaken : above = none := by simpa using untaken
  rw [untaken] at holding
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
  rcases branch_inv answered with ⟨icmp, answered⟩ | ⟨_, answered⟩
  swap
  · exact nothing answered
  obtain ⟨cast, casting, answered⟩ := Library.bind_ok_inv answered
  obtain ⟨_, noting, answered⟩ := Library.bind_ok_inv answered
  rcases branch_inv answered with ⟨_, answered⟩ | ⟨ours, answered⟩
  · exact nothing answered
  obtain ⟨message, slicing, answered⟩ := Library.bind_ok_inv answered
  obtain ⟨sum, summing, answered⟩ := Library.bind_ok_inv answered
  rcases branch_inv answered with ⟨good, answered⟩ | ⟨_, answered⟩
  swap
  · exact nothing answered
  obtain ⟨kind, kinding, answered⟩ := Library.bind_ok_inv answered
  iterate 2 obtain ⟨_, _, answered⟩ := Library.bind_ok_inv answered
  rcases branch_inv answered with ⟨_, answered⟩ | ⟨_, answered⟩
  · iterate 6 obtain ⟨_, _, answered⟩ := Library.bind_ok_inv answered
    exact .echo4 (whole packet header unit4 parsing) answered
  rcases branch_inv answered with ⟨five, answered⟩ | ⟨_, answered⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at good
    obtain ⟨long, zero⟩ := good
    rw [five] at kinding
    rw [zero] at summing
    exact (never found packet header cast message finding unit4 holding parsing casting
      (by rintro rfl; exact ours (Library.ok_inj noting).symm)
      ⟨icmp, slicing, by scalar_tac, summing⟩ kinding).elim
  · exact nothing answered

/-- What `v4::fragment` checks of the length of a fragment before it opens a slot. -/
theorem fragment_fits4 {data : Slice U8} {start most room : Usize} (small : ¬ Slice.len data > most)
    (rooming : most - Slice.len data = ok room) (inside : ¬ start > room) : start.val + data.length ≤ most.val := by
  have len : (Slice.len data).val = data.length := rfl
  have fits : ¬ most.val < (Slice.len data).val := fun h => small h
  obtain ⟨_, run, left, _⟩ := ok_of_spec (UScalar.sub_spec (x := most) (y := Slice.len data) (by omega))
  cases Library.ok_inj (run.symm.trans rooming)
  have : ¬ room.val < start.val := fun h => inside h
  omega

/-- `v4::fragment`, from the IP layer the call found, when the datagram it completes, if any, is no
Redirect. -/
theorem IpOwedKept.fragment4 (cut : IpClocksCut call.clock) {now : U64}
    (enters : Entered4 call now ip)
    {link : fictionet_interface_packets.LinkCast} {packet : Slice U8} {said : _}
    (op : call.op = .arrive (.Packet (.Ipv4 packet link)) said)
    (never : ∀ middle slot found unit header cast message, Completes4 ip middle now link packet slot →
      reasm.Reassembly.slot (ipMem R MB) middle.reasm slot = ok found → Unit4 middle.reasm slot unit →
      v4.held (ipMem R MB) middle.host found.cast unit = ok none → v4.taken unit = ok (some header) →
      v4.Host.addressed4 (ipMem R MB) middle.host header.source header.destination found.cast = ok cast →
      cast ≠ .Not → Message4 header unit message → Slice.index_usize message 0#usize = ok 5#u8 → False) {answer : _}
    (run : v4.fragment (ipMem R MB) ip now link packet = ok (answer, done)) : IpOwedKept call ip.host done.host := by
  have asked := enters.1
  have same : ip.reasm = call.before.reasm := by obtain ⟨_, _, _, rfl⟩ := enters; rfl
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
  obtain ⟨eights, multiple, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨even, run⟩
  · exact .lastIp run (.refl _ _)
  have whole8 : header.more_fragments = true → eights = true := fun more => by simpa [more] using even
  rcases branch_inv run with ⟨_, run⟩ | ⟨small, run⟩
  · exact .lastIp run (.refl _ _)
  obtain ⟨_, rooming, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨inside, run⟩
  · exact .lastIp run (.refl _ _)
  have room := fragment_fits4 small rooming inside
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
  have settles : call.op.Settles := .inl ⟨packet, link, said, op⟩
  refine (IpOwedKept.expire_key settles cut first (fun _ _ _ finds active over cutting keeps => by
    rw [same] at finds active over ⊢
    exact .arrived4 op parsing enters choice finds active over cutting keeps) expiring).trans ?_
  obtain ⟨⟨slot, opened⟩, opening, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨some_, run⟩
  · exact .lastIp run (.refl _ _)
  have moved := (IpOwedQuiet.clock (call := call) settles expired.host first).kept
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
    have path : Completes4 ip { expired with host := { expired.host with now := clock }, reasm := kept } now link
        packet slot := ⟨header, expired, opened, ended, marked, placed, kept, clock, start, stop, data, parsing, starting,
      slicing, ⟨eights, multiple, whole8⟩, room, stopping, choice, expiring, opening, some_, ending, marking, placing,
      keeping, completing, rfl⟩
    refine moved.trans (.reassembled4 (now := clock)
      (fun found unit inner cast message => never _ slot found unit inner cast message path)
      (fun unit inner unit4 taken => ⟨packet, link, said, op, .inr ⟨now, ip, _, slot, enters, path, unit4, taken, rfl⟩⟩) run)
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

/-- `v4::arrive`, for any octets, from the IP layer the call found, when the call decodes no Redirect. -/
theorem IpOwedKept.arrive4 (cut : IpClocksCut call.clock) {now : U64}
    (enters : Entered4 call now ip)
    {link : fictionet_interface_packets.LinkCast} {packet : Slice U8} {said : _}
    (op : call.op = .arrive (.Packet (.Ipv4 packet link)) said)
    (never : ¬ ∃ host sender message, Redirected call host sender message) {answer : _}
    (run : v4.arrive (ipMem R MB) ip now link packet = ok (answer, done)) : IpOwedKept call ip.host done.host := by
  unfold v4.arrive at run
  obtain ⟨parsed, parsing, run⟩ := Library.bind_ok_inv run
  cases parsed with
  | none => exact .lastIp run (.refl _ _)
  | some header =>
  obtain ⟨cast, casting, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, noting, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨some_, run⟩
  · obtain ⟨⟨state, _⟩, stating, run⟩ := Library.bind_ok_inv run
    have same : { ip.host with acquiring4 := state } = ip.host := by
      have kept : ip.host.acquiring4 = state := by
        split at stating <;> rename_i is <;> rw [is] <;> exact (Library.ok_pair_inj stating).1
      rw [← kept]
    rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      exact .lastIp run (by change IpOwedKept call ip.host { ip.host with acquiring4 := state }; rw [same]; exact .refl _ _)
    · exact .lastIp run (by change IpOwedKept call ip.host { ip.host with acquiring4 := state }; rw [same]; exact .refl _ _)
  have ours : cast ≠ .Not := by rintro rfl; exact some_ (Library.ok_inj noting).symm
  obtain ⟨broken, breaking, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨is, run⟩ | ⟨is, run⟩
  · rw [is] at breaking
    exact .fragment4 cut enters op (fun middle slot found unit inner arrived message path finding joins untaken
      taken reached here reads kind => never ⟨_, _, _, .completed op parsing casting ours breaking enters path joins
        finding untaken taken reached here reads kind⟩) run
  obtain ⟨⟨_, other⟩, delivered, run⟩ := Library.bind_ok_inv run
  refine .lastIp run ?_
  change IpOwedKept call ip.host other
  unfold v4.deliver at delivered
  rcases branch_inv delivered with ⟨icmp, delivered⟩ | ⟨_, delivered⟩
  · refine .icmp4 cut enters rfl op (fun other message ready parsed slicing long summing kind place => ?_) delivered
    cases Library.ok_inj (parsing.symm.trans parsed)
    exact never ⟨_, _, _, .whole op enters parsing casting ours (by simpa [is] using breaking)
      ⟨icmp, slicing, long, summing⟩ kind place⟩
  iterate 2 obtain ⟨_, _, delivered⟩ := Library.bind_ok_inv delivered
  exact .last delivered (.refl _ _)

end StackGlue.Poll
