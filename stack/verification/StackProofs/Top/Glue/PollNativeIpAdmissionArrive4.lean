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

variable {R MB : Usize} {clocks : U64 → Prop} {host after : StackDifftest.StackHost R MB} {ip done : StackEffect.StackIp R MB}

/-- An IPv4 Echo is answered, or not. -/
theorem IpOwedKept.echo4 {header : fictionet_proto_ip.ipv4.Header} {request : fictionet_proto_ip.icmp.Echo}
    {packet : Slice U8} (run : v4.echo (ipMem R MB) host header request packet = ok after) : IpOwedKept clocks host after :=
  IpAdmissionMade.kept (.echo4 run) fun reads => made_v4_echo ipMem_laws reads run

/-- Only the clock is set. -/
theorem IpOwedQuiet.clock (host : StackDifftest.StackHost R MB) {now : U64} (time : clocks now) :
    IpOwedQuiet clocks host { host with now := now } :=
  .of_fields (.inr time) (.inl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- The clock a tick answers is one of the call's. -/
theorem tick_clock (cut : IpClocksCut clocks) {now clock : U64} (time : clocks now) (here : clocks host.now)
    (run : Host.tick (ipMem R MB) host now = ok (clock, after)) : clocks clock := by
  unfold Host.tick at run
  obtain ⟨_, cutting, run⟩ := Library.bind_ok_inv run
  split at run <;> rw [← (Library.ok_pair_inj run).1]
  · exact cut _ time _ cutting
  · exact here

/-- The clock moves, and again to exactly `now` when the host has IPv4 routes. -/
theorem IpOwedKept.moved (cut : IpClocksCut clocks) {now clock : U64} (time : clocks now)
    {moved : StackDifftest.StackHost R MB} (ticked : Host.tick (ipMem R MB) host now = ok (clock, moved))
    (run : (if (moved.routes4_len != 0#usize) = true then Host.set_now (ipMem R MB) moved clock else ok moved) =
      ok after) : IpOwedKept clocks host after := by
  refine .timed fun here => (IpOwedQuiet.tick cut time ticked).kept.trans ?_
  split at run
  · exact (IpOwedQuiet.set_now cut (tick_clock cut time here ticked) run).kept
  · rw [← Library.ok_inj run]; exact .refl _ _

/-- A message that only moves the clock. -/
theorem IpOwedKept.clocked (cut : IpClocksCut clocks) {now : U64} (time : clocks now) {α : Type}
    {first answer : α}
    (run : (do
      let (clock, moved) ← Host.tick (ipMem R MB) host now
      if (moved.routes4_len != 0#usize) = true then do
        let other ← Host.set_now (ipMem R MB) moved clock
        ok (first, other)
      else ok (first, moved)) = ok (answer, after)) :
    IpOwedKept clocks host after := by
  obtain ⟨⟨_, _⟩, ticked, run⟩ := Library.bind_ok_inv run
  refine .timed fun here => (IpOwedQuiet.tick cut time ticked).kept.trans ?_
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  · obtain ⟨_, set, run⟩ := Library.bind_ok_inv run
    exact .last run (IpOwedQuiet.set_now cut (tick_clock cut time here ticked) set).kept
  · exact .last run (.refl _ _)

/-- `v4::icmp`: an Echo is answered, a Redirect is learned, an error goes up, the rest is
dropped. -/
theorem IpOwedKept.icmp4 (cut : IpClocksCut clocks) {now : U64} (time : clocks now) {arrived : v4.Arrived} {packet : Slice U8} {answer : _}
    (run : v4.icmp (ipMem R MB) host now arrived packet = ok (answer, after)) : IpOwedKept clocks host after := by
  unfold v4.icmp at run
  obtain ⟨parsed, _, run⟩ := Library.bind_ok_inv run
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
      refine (IpOwedKept.settle cut time settling).trans ?_
      rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
      · exact .last run (.refl _ _)
      obtain ⟨⟨_, _⟩, ticked, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, moved, run⟩ := Library.bind_ok_inv run
      refine (IpOwedKept.moved cut time ticked moved).trans ?_
      iterate 6 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, made, run⟩ := Library.bind_ok_inv run
      exact .last run (.echo4 made)
    · obtain ⟨⟨_, _⟩, ticked, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, moved, run⟩ := Library.bind_ok_inv run
      refine (IpOwedKept.moved cut time ticked moved).trans ?_
      iterate 6 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, made, run⟩ := Library.bind_ok_inv run
      exact .last run (.echo4 made)
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  · rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
    · obtain ⟨settled, settling, run⟩ := Library.bind_ok_inv run
      refine (IpOwedKept.settle cut time settling).trans ?_
      rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
      · exact .last run (.refl _ _)
      obtain ⟨⟨_, _⟩, ticked, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, moved, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, learned, run⟩ := Library.bind_ok_inv run
      exact (IpOwedKept.moved cut time ticked moved).trans (.last run (.redirect learned))
    · obtain ⟨⟨_, _⟩, ticked, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, moved, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, learned, run⟩ := Library.bind_ok_inv run
      exact (IpOwedKept.moved cut time ticked moved).trans (.last run (.redirect learned))
  obtain ⟨⟨_, _⟩, ticked, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, moved, run⟩ := Library.bind_ok_inv run
  refine (IpOwedKept.moved cut time ticked moved).trans ?_
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  · exact .last run (.refl _ _)
  obtain ⟨above, _, run⟩ := Library.bind_ok_inv run
  cases above <;> exact .last run (.refl _ _)

/-- `Ip::end_slot`: a datagram that was not finished in time, with Time Exceeded when its
first fragment came. -/
theorem IpOwedKept.end_slot (cut : IpClocksCut clocks) {now : U64} (time : clocks now) {slot : Usize}
    (run : Ip.end_slot (ipMem R MB) ip slot now = ok done) : IpOwedKept clocks ip.host done.host := by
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
    · exact IpAdmissionMade.kept (.timedOut4 told) fun reads => made_v4_timed_out ipMem_laws reads told
    · exact IpAdmissionMade.kept (.timedOut6 told) fun reads => made_v6_timed_out ipMem_laws reads told
  · rw [← Library.ok_inj told]; exact .refl _ _

theorem IpOwedKept.expire_key (cut : IpClocksCut clocks) {now : U64} (time : clocks now) {key : reasm.Key}
    (run : Ip.expire_key (ipMem R MB) ip key now = ok done) : IpOwedKept clocks ip.host done.host := by
  unfold Ip.expire_key at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · exact .end_slot cut time run
    · rw [← Library.ok_inj run]; exact .refl _ _
  · rw [← Library.ok_inj run]; exact .refl _ _

/-- `v4::reassembled`: the whole datagram is held for its transport, or answered here. -/
theorem IpOwedKept.reassembled4 {now : U64} {slot : Usize} {answer : _}
    (run : v4.reassembled (ipMem R MB) ip now slot = ok (answer, done)) : IpOwedKept clocks ip.host done.host := by
  unfold v4.reassembled at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨whole, _⟩, _, run⟩ := Library.bind_ok_inv run
  cases whole with
  | false =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    exact .lastIp run (.refl _ _)
  | true =>
  obtain ⟨unit, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨above, _, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    exact .lastIp run (.refl _ _)
  obtain ⟨parsed, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨other, answered, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  refine .lastIp run ?_
  change IpOwedKept clocks ip.host other
  have nothing (same : ok ip.host = ok other) : IpOwedKept clocks ip.host other := by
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
    exact .echo4 answered
  rcases branch_inv answered with ⟨_, answered⟩ | ⟨_, answered⟩
  · exact .redirect answered
  · exact nothing answered

/-- The end of every IPv4 fragment that has a slot: wait for more, or the datagram is whole. -/
theorem IpOwedKept.complete4 {now : U64} {slot : Usize} {whole : Bool} {answer : _}
    (run : (if whole = true then v4.reassembled (ipMem R MB) ip now slot
      else ok (.Done, ip)) = ok (answer, done)) : IpOwedKept clocks ip.host done.host := by
  split at run
  · exact .reassembled4 run
  · rw [← (Library.ok_pair_inj run).2]; exact .refl _ _

theorem IpOwedKept.fragment4 (cut : IpClocksCut clocks) {now : U64} (time : clocks now) {link : fictionet_interface_packets.LinkCast} {packet : Slice U8}
    {answer : _} (run : v4.fragment (ipMem R MB) ip now link packet = ok (answer, done)) :
    IpOwedKept clocks ip.host done.host := by
  refine .timed fun start => ?_
  unfold v4.fragment at run
  obtain ⟨parsed, _, run⟩ := Library.bind_ok_inv run
  cases parsed with
  | none => exact .lastIp run (.refl _ _)
  | some header =>
  iterate 4 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  · exact .lastIp run (.refl _ _)
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  · exact .lastIp run (.refl _ _)
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  · exact .lastIp run (.refl _ _)
  obtain ⟨clock, choice, run⟩ := Library.bind_ok_inv run
  have first : clocks clock := by
    rcases branch_inv choice with ⟨_, same⟩ | ⟨_, same⟩ <;> rw [← Library.ok_inj same]
    · exact time
    · exact start
  iterate 4 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨expired, expiring, run⟩ := Library.bind_ok_inv run
  refine (IpOwedKept.expire_key cut first expiring).trans ?_
  obtain ⟨⟨slot, _⟩, _, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  · exact .lastIp run (.refl _ _)
  have moved := (IpOwedQuiet.clock (clocks := clocks) expired.host first).kept
  obtain ⟨⟨fits, _⟩, _, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  swap
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    exact .lastIp run moved
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨marked, _⟩, _, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  swap
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    exact .lastIp run moved
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    exact .lastIp run moved
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  swap
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    exact moved.trans (.complete4 run)
  iterate 2 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  swap
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    exact moved.trans (.complete4 run)
  iterate 2 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  iterate 3 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  exact moved.trans (.complete4 run)

/-- Nothing but the binding that acquires an address is written. -/
theorem IpOwedQuiet.acquiring (host : StackDifftest.StackHost R MB) (state : Acquiring) :
    IpOwedQuiet clocks host { host with acquiring4 := state } :=
  .of_fields (.inl rfl) (.inl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- `v4::arrive`, for any octets. -/
theorem IpOwedKept.arrive4 (cut : IpClocksCut clocks) {now : U64} (time : clocks now) {link : fictionet_interface_packets.LinkCast} {packet : Slice U8}
    {answer : _} (run : v4.arrive (ipMem R MB) ip now link packet = ok (answer, done)) :
    IpOwedKept clocks ip.host done.host := by
  unfold v4.arrive at run
  obtain ⟨parsed, _, run⟩ := Library.bind_ok_inv run
  cases parsed with
  | none => exact .lastIp run (.refl _ _)
  | some header =>
  obtain ⟨cast, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  · obtain ⟨⟨state, _⟩, _, run⟩ := Library.bind_ok_inv run
    rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      exact .lastIp run (IpOwedQuiet.acquiring ip.host state).kept
    · exact .lastIp run (IpOwedQuiet.acquiring ip.host state).kept
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  · exact .fragment4 cut time run
  obtain ⟨⟨_, other⟩, delivered, run⟩ := Library.bind_ok_inv run
  refine .lastIp run ?_
  change IpOwedKept clocks ip.host other
  unfold v4.deliver at delivered
  rcases branch_inv delivered with ⟨_, delivered⟩ | ⟨_, delivered⟩
  · exact .icmp4 cut time delivered
  iterate 2 obtain ⟨_, _, delivered⟩ := Library.bind_ok_inv delivered
  exact .last delivered (.refl _ _)

end StackGlue.Poll
