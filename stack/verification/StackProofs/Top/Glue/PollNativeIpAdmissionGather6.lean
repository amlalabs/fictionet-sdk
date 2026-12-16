import StackProofs.Top.Glue.PollNativeIpAdmissionArrive6

/-! An IPv6 fragment arrives, and any IPv6 packet: the book of owed messages goes on. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue
open StackEffect.Tx (ipMem)
open StackDriven (ipMem_laws)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {clocks : U64 → Prop} {host after : StackDifftest.StackHost R MB}
  {ip done : StackEffect.StackIp R MB}

/-- The end of a reassembly leaves the addresses to send from, when the clock is fresh. -/
theorem IpMoved6.end_slot {now : U64} {slot : Usize} (fresh : IpFresh6 ip.host now)
    (reads : IpAdmissionReads (ipMem R MB) ip.host (ipAdmissionView ip.host))
    (run : Ip.end_slot (ipMem R MB) ip slot now = ok done) : IpMoved6 ip.host done.host now := by
  unfold Ip.end_slot at run
  rw [fresh.cut, bind_ok] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨host, told, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  rw [← Library.ok_inj run]
  have moved := IpMoved6.clock fresh rfl
  have clocked : IpAdmissionReads (ipMem R MB) { ip.host with now := now }
      (ipAdmissionView { ip.host with now := now }) := by
    obtain ⟨_, fits4, fits6⟩ := ipAdmissionView_of_reads reads
    exact ipAdmissionView_reads _ fits4 fits6
  have wrote {about : StackBoundary.Frame → Prop}
      (made : IpAdmissionMade (ipMem R MB) (ipAdmissionView { ip.host with now := now }) about
        { ip.host with now := now } host) : IpMoved6 ip.host host now := by
    have same := (ipAdmissionView_of_reads made.reads).1
    refine ⟨fun address sends => by rw [same]; exact moved.still address sends, fresh.cut, ?_⟩
    exact .inr made.clock
  split at told
  · split at told
    · exact wrote (made_v4_timed_out ipMem_laws clocked told)
    · exact wrote (made_v6_timed_out ipMem_laws clocked told)
  · rw [← Library.ok_inj told]; exact moved

theorem IpMoved6.expire_key {now : U64} {key : reasm.Key} (fresh : IpFresh6 ip.host now)
    (reads : IpAdmissionReads (ipMem R MB) ip.host (ipAdmissionView ip.host))
    (run : Ip.expire_key (ipMem R MB) ip key now = ok done) : IpMoved6 ip.host done.host now := by
  unfold Ip.expire_key at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
    · exact .end_slot fresh reads run
    · rw [← Library.ok_inj run]; exact .refl fresh
  · rw [← Library.ok_inj run]; exact .refl fresh

/-- Without IPv6 routes the clock does not count: what can be sent from stays, at any clock. -/
structure Unrouted6 (host after : StackDifftest.StackHost R MB) : Prop where
  still : SendsStill6 host after
  none : (ipAdmissionView after).routes6 = []

theorem Unrouted6.trans_clock (first : Unrouted6 host after) (clock : U64) :
    SendsStill6 host { after with now := clock } := fun address sends =>
  SendsStill6.of_settings (host := after) (after := { after with now := clock }) ⟨rfl, rfl, rfl, rfl⟩
    (.inr first.none) address (first.still address sends)

theorem expire_key_unrouted6 {now : U64} {key : reasm.Key} (none : (ipAdmissionView ip.host).routes6 = [])
    (reads : IpAdmissionReads (ipMem R MB) ip.host (ipAdmissionView ip.host))
    (run : Ip.expire_key (ipMem R MB) ip key now = ok done) : Unrouted6 ip.host done.host := by
  have same : Unrouted6 ip.host ip.host := ⟨fun _ sends => sends, none⟩
  unfold Ip.expire_key at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  swap
  · rw [← Library.ok_inj run]; exact same
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  swap
  · rw [← Library.ok_inj run]; exact same
  unfold Ip.end_slot at run
  obtain ⟨clock, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨host, told, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  rw [← Library.ok_inj run]
  have clocked : IpAdmissionReads (ipMem R MB) { ip.host with now := clock }
      (ipAdmissionView { ip.host with now := clock }) := by
    obtain ⟨_, fits4, fits6⟩ := ipAdmissionView_of_reads reads
    exact ipAdmissionView_reads _ fits4 fits6
  have wrote {about : StackBoundary.Frame → Prop}
      (made : IpAdmissionMade (ipMem R MB) (ipAdmissionView { ip.host with now := clock }) about
        { ip.host with now := clock } host) : Unrouted6 ip.host host := by
    have view := (ipAdmissionView_of_reads made.reads).1
    exact ⟨fun address sends => by rw [view]; exact same.trans_clock clock address sends, by rw [view]; exact none⟩
  split at told
  · split at told
    · exact wrote (made_v4_timed_out ipMem_laws clocked told)
    · exact wrote (made_v6_timed_out ipMem_laws clocked told)
  · rw [← Library.ok_inj told]; exact ⟨same.trans_clock clock, none⟩

/-- The stack's reassembly memory. -/
abbrev StackReasm (R MB : Usize) :=
  reasm.Reassembly (fictionet_stack.IpArena R MB) (Std.Array Cidr4 4#usize) (Std.Array Cidr6 4#usize)
    (Std.Array routes.Route4 8#usize) (Std.Array routes.Route6 8#usize) (Std.Array reasm.Slot 4#usize)
    (Std.Array U8 R) (Std.Array icmp.Message 4#usize) (Std.Array U8 MB) (Std.Array PathMtu4 61#usize)
    (Std.Array Pmtu6 61#usize)

/-- What `v6::gather` does with the headers of a first fragment: the slot keeps them, once. -/
def keepHeaders6 (gathered : StackReasm R MB) (slot start at_ : Usize) (packet data : Slice U8)
    (link : fictionet_interface_packets.LinkCast) (fragment : fictionet_proto_ip.ipv6.Fragment)
    (header : fictionet_proto_ip.ipv6.Packet) : Result (StackReasm R MB) := do
  if start = 0#usize then
    let slots ← (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref gathered.slots
    let found ← Slice.index_usize slots slot
    if found.head = 0#usize then
      let headers ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) packet
        { «end» := at_ }
      let kept ← reasm.Reassembly.keep_headers (ipMem R MB) gathered slot headers
      let (slots, back) ← (ipMem R MB).coreconvertAsMutSelf_SlotsSliceSlotInst.as_mut kept.slots
      let (old, put) ← Slice.index_mut_usize slots slot
      let (quote, unquote) ← lift (Array.to_slice_mut old.zero_quote)
      let after ← at_ + 8#usize
      let octets ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) packet
        { start := at_, «end» := after }
      let copied ← core.slice.Slice.copy_from_slice core.marker.CopyU8 quote octets
      ok { kept with slots := back (put { old with
        zero := Slice.len data, cast := link, next := fragment.next_header, field := header.field,
        zero_quote := unquote copied }) }
    else ok gathered
  else ok gathered

/-- The fragment `packet` completes a datagram, and `middle` is the IP layer that
`v6::reassembled` is then called with, for `slot`: every value is the one the code computed. -/
structure Completes6 (ip middle : StackEffect.StackIp R MB) (now : U64)
    (link : fictionet_interface_packets.LinkCast) (packet : Slice U8)
    (header : fictionet_proto_ip.ipv6.Packet) (at_ slot : Usize) : Prop where
  path : ∃ (fragment : fictionet_proto_ip.ipv6.Fragment) (expired : StackEffect.StackIp R MB)
      (opened placed ended marked kept : StackReasm R MB) (clock : U64) (start stop after : Usize) (data : Slice U8)
      (code : U8),
    fictionet_proto_ip.ipv6.fragment_at packet at_ = ok (some fragment) ∧
    UScalar.cast .Usize fragment.offset * 8#usize = ok start ∧ at_ + 8#usize = ok after ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) packet
      { start := after, «end» := header.end } = ok data ∧
    (0 < data.length ∧ at_.val ≤ 128 ∧ start.val + data.length ≤ ip.reasm.data_max.val) ∧ start + Slice.len data = ok stop ∧
    (if now > ip.host.now then ok now else ok ip.host.now) = ok clock ∧
    (let key : reasm.Key := ⟨header.source, header.destination, fragment.identification, .V6, 0#u8⟩
     Ip.expire_key (ipMem R MB) ip key clock = ok expired ∧
     v4.slot_for (ipMem R MB) expired.reasm key clock v6.REASSEMBLY_MS = ok (slot, opened)) ∧
    slot ≠ opened.count ∧
    reasm.Reassembly.place (ipMem R MB) opened slot start data .Refused = ok (.In, placed) ∧
    reasm.Reassembly.ends (ipMem R MB) placed slot stop fragment.more = ok (true, ended) ∧
    fictionet_proto_ip.ipv6.ecn packet = ok code ∧
    reasm.Reassembly.mark_ecn (ipMem R MB) ended slot code = ok (true, marked) ∧
    keepHeaders6 marked slot start at_ packet data link fragment header = ok kept ∧
    reasm.Reassembly.complete (ipMem R MB) kept slot = ok true ∧
    middle = { expired with host := { expired.host with now := clock }, reasm := kept }

/-- What `v6::gather` checks of a fragment before it opens a slot. -/
theorem fragment_fits6 {data : Slice U8} {empty : Bool} {at_ start most room : Usize}
    (emptying : core.slice.Slice.is_empty data = ok empty) (some : ¬ empty = true) (short : ¬ at_ > reasm.HEAD)
    (small : ¬ Slice.len data > most) (rooming : most - Slice.len data = ok room) (inside : ¬ start > room) :
    0 < data.length ∧ at_.val ≤ 128 ∧ start.val + data.length ≤ most.val := by
  obtain ⟨_, run, none⟩ := ok_of_spec (core.slice.Slice.is_empty_spec data)
  cases Library.ok_inj (run.symm.trans emptying)
  have len : (Slice.len data).val = data.length := rfl
  have head : (reasm.HEAD : Usize).val = 128 := by simp [reasm.HEAD]
  have fits : ¬ most.val < (Slice.len data).val := fun h => small h
  obtain ⟨_, run, left, _⟩ := ok_of_spec (UScalar.sub_spec (x := most) (y := Slice.len data) (by omega))
  cases Library.ok_inj (run.symm.trans rooming)
  have : ¬ room.val < start.val := fun h => inside h
  have : ¬ (reasm.HEAD : Usize).val < at_.val := fun h => short h
  refine ⟨?_, by omega, by omega⟩
  by_contra no
  exact some (none.mpr (by omega))

/-- `v6::gather`. `whole` says that a datagram this fragment completes goes where the
fragment goes. -/
theorem IpOwedKept.gather6 (cut : IpClocksCut clocks) {now : U64} (time : clocks now) (fresh : IpFresh6 ip.host now)
    {link : fictionet_interface_packets.LinkCast} {packet : Slice U8} {header : fictionet_proto_ip.ipv6.Packet}
    {at_ : Usize}
    (own : v6.multicast header.destination = ok false →
      (ipAdmissionView ip.host).sends6 header.destination = true)
    (whole : ∀ middle slot, Completes6 ip middle now link packet header at_ slot →
      WholeNamed6 middle slot header.destination)
    {answer : _} (run : v6.gather (ipMem R MB) ip now link packet header at_ = ok (answer, done)) :
    IpOwedKept clocks ip.host done.host := by
  refine .timed fun here => .withReads fun reads => ?_
  unfold v6.gather at run
  obtain ⟨found, finding, run⟩ := Library.bind_ok_inv run
  cases found with
  | none => exact .lastIp run (.refl _ _)
  | some fragment =>
  obtain ⟨_, casting, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj casting
  obtain ⟨start, starting, run⟩ := Library.bind_ok_inv run
  obtain ⟨after, aftering, run⟩ := Library.bind_ok_inv run
  obtain ⟨data, slicing, run⟩ := Library.bind_ok_inv run
  obtain ⟨empty, emptying, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨some, run⟩
  · exact .lastIp run (.refl _ _)
  rcases branch_inv run with ⟨_, run⟩ | ⟨short, run⟩
  · exact .lastIp run (.refl _ _)
  rcases branch_inv run with ⟨_, run⟩ | ⟨small, run⟩
  · exact .lastIp run (.refl _ _)
  obtain ⟨room, rooming, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨inside, run⟩
  · exact .lastIp run (.refl _ _)
  have fits := fragment_fits6 emptying some short small rooming inside
  obtain ⟨clock, choice, run⟩ := Library.bind_ok_inv run
  have first : clocks clock := by
    rcases branch_inv choice with ⟨_, same⟩ | ⟨_, same⟩ <;> rw [← Library.ok_inj same]
    · exact time
    · exact here
  have freshClock : IpFresh6 ip.host clock ∨ ip.host.routes6_len = 0#usize := by
    rcases fresh.fresh with none | same
    · exact .inr none
    · refine .inl ?_
      rcases branch_inv choice with ⟨_, is⟩ | ⟨_, is⟩ <;> rw [← Library.ok_inj is]
      · exact fresh
      · rw [same]; exact fresh
  obtain ⟨stop, stopping, run⟩ := Library.bind_ok_inv run
  obtain ⟨expired, expiring, run⟩ := Library.bind_ok_inv run
  refine (IpOwedKept.expire_key cut first expiring).trans ?_
  obtain ⟨⟨slot, opened⟩, opening, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨some, run⟩
  · exact .lastIp run (.refl _ _)
  have moved := (IpOwedQuiet.clock (clocks := clocks) expired.host first).kept
  obtain ⟨⟨fits, placed⟩, placing, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, overlaps, run⟩ := Library.bind_ok_inv run
  cases fits with
  | Overlap =>
    cases Library.ok_inj overlaps
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    exact .lastIp run moved
  | In =>
  cases Library.ok_inj overlaps
  obtain ⟨⟨ends, ended⟩, ending, run⟩ := Library.bind_ok_inv run
  cases ends with
  | false =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    exact .lastIp run moved
  | true =>
  obtain ⟨code, coding, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨marks, marked⟩, marking, run⟩ := Library.bind_ok_inv run
  cases marks with
  | false =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    exact .lastIp run moved
  | true =>
  rcases branch_inv run with ⟨_, run⟩ | ⟨no, run⟩
  swap
  · exact (no rfl).elim
  -- The last step, once the headers are kept.
  have finish {kept : StackReasm R MB}
      (keeping : keepHeaders6 marked slot start at_ packet data link fragment header = ok kept)
      (run : (do
        let whole ← reasm.Reassembly.complete (ipMem R MB) kept slot
        if whole = true then
          v6.reassembled (ipMem R MB)
            { expired with host := { expired.host with now := clock }, reasm := kept } clock slot
        else
          ok (fictionet_core.layer.Arrival.Done,
            { expired with host := { expired.host with now := clock }, reasm := kept })) =
          ok (answer, done)) : IpOwedKept clocks expired.host done.host := by
    obtain ⟨completes, completing, run⟩ := Library.bind_ok_inv run
    cases completes with
    | false => exact .lastIp run moved
    | true =>
    refine moved.trans (.reassembled6 (whole _ slot ⟨fragment, expired, opened, placed, ended, marked, kept, clock,
      start, stop, after, data, code, finding, starting, aftering, slicing, fits, stopping, choice, ⟨expiring, opening⟩,
      some, placing, ending, coding, marking, keeping, completing, rfl⟩) ?_ run)
    intro unicast
    have still : SendsStill6 ip.host { expired.host with now := clock } := by
      rcases freshClock with freshClock | none
      · have first := IpMoved6.expire_key freshClock reads expiring
        exact (first.trans (.clock first.fresh rfl)).still
      · exact (expire_key_unrouted6 (routes6_none none) reads expiring).trans_clock clock
    exact still _ (own unicast)
  rcases branch_inv run with ⟨zero, run⟩ | ⟨later, run⟩
  swap
  · exact finish (by rw [keepHeaders6, ite_eq_right later]) run
  obtain ⟨slots, reading, run⟩ := Library.bind_ok_inv run
  obtain ⟨old, indexing, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨empty, run⟩ | ⟨filled, run⟩
  swap
  · exact finish (by
      rw [keepHeaders6, ite_eq_left zero, reading, bind_ok, indexing, bind_ok, ite_eq_right filled]) run
  obtain ⟨headers, cutting, run⟩ := Library.bind_ok_inv run
  obtain ⟨held, keeping, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨places, back⟩, opened_, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨gathering, put⟩, pointing, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨quote, unquote⟩, quoting, run⟩ := Library.bind_ok_inv run
  obtain ⟨octets, copying, run⟩ := Library.bind_ok_inv run
  obtain ⟨copied, copied_, run⟩ := Library.bind_ok_inv run
  refine finish ?_ run
  rw [keepHeaders6, ite_eq_left zero, reading, bind_ok, indexing, bind_ok, ite_eq_left empty, cutting, bind_ok,
    keeping, bind_ok, opened_, bind_ok]
  simp only [Std.uncurry_apply_pair]
  rw [pointing, bind_ok]
  simp only [Std.uncurry_apply_pair]
  rw [quoting, bind_ok]
  simp only [Std.uncurry_apply_pair]
  rw [aftering, bind_ok, copying, bind_ok, copied_, bind_ok]

/-- `v6::arrive`, for any octets, on a host whose clock is fresh. -/
theorem IpOwedKept.arrive6 (cut : IpClocksCut clocks) {now : U64} (time : clocks now) (fresh : IpFresh6 ip.host now)
    {link : fictionet_interface_packets.LinkCast} {packet : Slice U8}
    (whole : ∀ header at_ middle slot,
      fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes
        packet = ok (.Ok header) → header.tail = .Fragment at_ →
      Completes6 ip middle now link packet header at_ slot → WholeNamed6 middle slot header.destination)
    {answer : _} (run : v6.arrive (ipMem R MB) ip now link packet = ok (answer, done)) :
    IpOwedKept clocks ip.host done.host := by
  refine .withReads fun reads => ?_
  unfold v6.arrive at run
  obtain ⟨decoded, parse, run⟩ := Library.bind_ok_inv run
  obtain ⟨ends, ending, run⟩ := Library.bind_ok_inv run
  cases ends with
  | none => exact .lastIp run (.refl _ _)
  | some ends =>
  obtain ⟨source, destination⟩ := ends
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  swap
  · exact .lastIp run (.refl _ _)
  obtain ⟨_, taken, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨is, run⟩ | ⟨_, run⟩
  swap
  · exact .lastIp run (.refl _ _)
  rw [is] at taken
  have last := run
  clear run
  cases decoded with
  | Ok header =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Library.ok_inj ending))
    have run : (match header.tail with
        | .Upper _ _ => do
          let (a, other) ← v6.deliver (ipMem R MB) ip.host now header link false packet
          ok (a, { ip with host := other })
        | .Ipsec _ _ => do
          let (a, other) ← v6.deliver (ipMem R MB) ip.host now header link false packet
          ok (a, { ip with host := other })
        | .NoNext _ => do
          let (a, other) ← v6.deliver (ipMem R MB) ip.host now header link false packet
          ok (a, { ip with host := other })
        | .Fragment at_ => v6.gather (ipMem R MB) ip now link packet header at_) = ok (answer, done) := last
    have own : v6.multicast header.destination = ok false →
        (ipAdmissionView ip.host).sends6 header.destination = true := reads.sends6_of_for_us6 taken
    have echo : EchoOwn6 ip.host packet := fun other parsed unicast => by
      cases Library.ok_inj (parse.symm.trans parsed)
      exact own unicast
    split at run
    case h_4 at_ tail => exact .gather6 cut time fresh own (fun middle slot => whole header at_ middle slot parse tail) run
    all_goals
      obtain ⟨⟨_, other⟩, delivered, run⟩ := Library.bind_ok_inv run
      exact .lastIp run (.deliver6 cut time fresh echo delivered)
  | Err refusal =>
    obtain ⟨problem, _, run⟩ := Library.bind_ok_inv last
    cases problem with
    | none => exact .lastIp run (.refl _ _)
    | some problem =>
    rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
    · obtain ⟨settled, settling, run⟩ := Library.bind_ok_inv run
      refine (IpOwedKept.settle cut time settling).trans ?_
      rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
      · exact .lastIp run (.refl _ _)
      obtain ⟨⟨_, _⟩, ticked, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, told, run⟩ := Library.bind_ok_inv run
      exact (IpOwedQuiet.tick cut time ticked).kept.trans (.lastIp run (.parameter6 told))
    · obtain ⟨⟨_, _⟩, ticked, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, told, run⟩ := Library.bind_ok_inv run
      exact (IpOwedQuiet.tick cut time ticked).kept.trans (.lastIp run (.parameter6 told))

end StackGlue.Poll
