import StackProofs.Top.Glue.PollNativeIpCompletes
import StackProofs.Top.Glue.PollNativeIpAdmissionArrive6
import IpLayer.Top.LaterClock

/-! An IPv6 fragment arrives, and any IPv6 packet: the book of owed messages goes on. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue
open StackEffect.Tx (ipMem)
open StackDriven (ipMem_laws)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {call : IpCallAt R MB} {host after : StackDifftest.StackHost R MB}
  {ip done : StackEffect.StackIp R MB}

/-- The end of a reassembly leaves the addresses to send from, when the clock is fresh. -/
theorem IpMoved6.end_slot {now : U64} {slot : Usize} (fresh : IpFresh6 ip.host now)
    (reads : IpAdmissionReads (ipMem R MB) ip.host (ipAdmissionView ip.host))
    (run : Ip.end_slot (ipMem R MB) ip slot now = ok done) : IpMoved6 ip.host done.host now := by
  unfold Ip.end_slot at run
  obtain ⟨called, cutting, run⟩ := Library.bind_ok_inv run
  have below : called.val ≤ now.val := call_time_le cutting
  obtain ⟨installed, pick, run⟩ := Library.bind_ok_inv run
  have keeps : (ipAdmissionView ip.host).routes6 = [] ∨ installed = ip.host.now :=
    fresh.fresh.imp id fun early =>
      UScalar.eq_of_val_eq (by rw [IpLayerHost.later_clock_val pick]; omega)
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨host, told, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  rw [← Library.ok_inj run]
  have moved := IpMoved6.clock fresh keeps
  have clocked : IpAdmissionReads (ipMem R MB) { ip.host with now := installed }
      (ipAdmissionView { ip.host with now := installed }) := by
    obtain ⟨_, fits4, fits6⟩ := ipAdmissionView_of_reads reads
    exact ipAdmissionView_reads _ fits4 fits6
  have wrote {about : StackBoundary.Frame → Prop}
      (made : IpAdmissionMade (ipMem R MB) (ipAdmissionView { ip.host with now := installed }) about
        { ip.host with now := installed } host) : IpMoved6 ip.host host now := by
    have same := (ipAdmissionView_of_reads made.reads).1
    refine ⟨fun address sends => by rw [same]; exact moved.still address sends, ⟨?_⟩, ?_, ?_⟩
    · rw [same, made.clock]; exact moved.fresh.fresh
    · rw [same]; exact moved.routes
    · rw [made.clock]; exact moved.keeps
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
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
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
theorem IpOwedKept.gather6 (cut : IpClocksCut call.clock) {now : U64} (time : call.clock now) (fresh : IpFresh6 ip.host now)
    (entered : Entered6 call now ip) {group : Bool} {said : _}
    {link : fictionet_interface_packets.LinkCast} {packet : Slice U8} {header : fictionet_proto_ip.ipv6.Packet}
    {at_ : Usize} (op : call.op = .arrive (.Packet (.Ipv6 packet group)) said) (framed : cast6 group = ok link)
    (parse : fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes packet = ok (.Ok header))
    (tail : header.tail = .Fragment at_)
    (own : v6.multicast header.destination = ok false →
      (ipAdmissionView ip.host).sends6 header.destination = true)
    (whole : ∀ middle slot, Completes6 ip middle now link packet header at_ slot →
      WholeNamed6 middle slot header.destination)
    {answer : _} (run : v6.gather (ipMem R MB) ip now link packet header at_ = ok (answer, done)) :
    IpOwedKept call ip.host done.host := by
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
  have first : call.clock clock := by
    rcases branch_inv choice with ⟨_, same⟩ | ⟨_, same⟩ <;> rw [← Library.ok_inj same]
    · exact time
    · exact here
  have freshClock : (IpFresh6 ip.host clock ∧ clock = ip.host.now) ∨
      (ipAdmissionView ip.host).routes6 = [] := by
    rcases fresh.fresh with none | early
    · exact .inr none
    · refine .inl ?_
      rcases branch_inv choice with ⟨later, is⟩ | ⟨_, is⟩ <;> rw [← Library.ok_inj is]
      · have : ip.host.now.val < now.val := later
        omega
      · exact ⟨⟨.inr (Nat.le_refl _)⟩, rfl⟩
  obtain ⟨stop, stopping, run⟩ := Library.bind_ok_inv run
  obtain ⟨expired, expiring, run⟩ := Library.bind_ok_inv run
  have settles : call.op.Settles := .inr (.inl ⟨packet, group, said, op⟩)
  have same : ip.reasm = call.before.reasm := by obtain ⟨_, _, _, rfl⟩ := entered; rfl
  refine (IpOwedKept.expire_key settles cut first (fun _ _ _ finds active over cutting keeps => by
    rw [same] at finds active over ⊢
    exact .arrived6 op entered parse finding choice finds active over cutting keeps) expiring).trans ?_
  obtain ⟨⟨slot, opened⟩, opening, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨some, run⟩
  · exact .lastIp run (.refl _ _)
  have moved := (IpOwedQuiet.clock (call := call) settles expired.host first).kept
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
          ok (answer, done)) : IpOwedKept call expired.host done.host := by
    obtain ⟨completes, completing, run⟩ := Library.bind_ok_inv run
    cases completes with
    | false => exact .lastIp run moved
    | true =>
    have path : Completes6 ip { expired with host := { expired.host with now := clock }, reasm := kept } now link packet
        header at_ slot := ⟨fragment, expired, opened, placed, ended, marked, kept, clock, start, stop, after, data, code,
      finding, starting, aftering, slicing, fits, stopping, choice, ⟨expiring, opening⟩, some, placing, ending, coding,
      marking, keeping, completing, rfl⟩
    refine moved.trans (.reassembled6 (now := clock) rfl (fun cast unit unit6 => ⟨packet, group, said, now, ip, link, header, at_, _, slot,
      op, entered, framed, parse, tail, path, unit6, rfl⟩) (whole _ slot path) ?_ run)
    intro unicast
    have still : SendsStill6 ip.host { expired.host with now := clock } := by
      rcases freshClock with ⟨freshClock, same⟩ | none
      · have first := IpMoved6.expire_key freshClock reads expiring
        refine (first.trans (.clock first.fresh ?_)).still
        rcases first.keeps with none | back
        · exact .inl (first.routes.trans none)
        · exact .inr (same.trans back.symm)
      · exact (expire_key_unrouted6 none reads expiring).trans_clock clock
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
theorem IpOwedKept.arrive6 (cut : IpClocksCut call.clock) {now : U64} (time : call.clock now) (fresh : IpFresh6 ip.host now)
    (entered : Entered6 call now ip) {group : Bool} {said : _}
    {link : fictionet_interface_packets.LinkCast} {packet : Slice U8}
    (op : call.op = .arrive (.Packet (.Ipv6 packet group)) said) (framed : cast6 group = ok link)
    (whole : ∀ header at_ middle slot,
      fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes
        packet = ok (.Ok header) → header.tail = .Fragment at_ →
      Completes6 ip middle now link packet header at_ slot → WholeNamed6 middle slot header.destination)
    {answer : _} (run : v6.arrive (ipMem R MB) ip now link packet = ok (answer, done)) :
    IpOwedKept call ip.host done.host := by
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
    case h_4 at_ tail => exact .gather6 cut time fresh entered op framed parse tail own (fun middle slot => whole header at_ middle slot parse tail) run
    all_goals
      obtain ⟨⟨_, other⟩, delivered, run⟩ := Library.bind_ok_inv run
      exact .lastIp run (.deliver6 cut time fresh entered rfl op echo parse delivered)
  | Err refusal =>
    obtain ⟨problem, posing, run⟩ := Library.bind_ok_inv last
    cases problem with
    | none => exact .lastIp run (.refl _ _)
    | some problem =>
    rcases branch_inv run with ⟨full, run⟩ | ⟨free, run⟩
    · obtain ⟨settled, settling, run⟩ := Library.bind_ok_inv run
      refine (IpOwedKept.settle (.arrive6 ⟨packet, group, said, op⟩ entered) cut time settling).trans ?_
      rcases branch_inv run with ⟨_, run⟩ | ⟨freed, run⟩
      · exact .lastIp run (.refl _ _)
      obtain ⟨⟨_, _⟩, ticked, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, told, run⟩ := Library.bind_ok_inv run
      exact (IpOwedQuiet.tick cut time ticked).kept.trans (.lastIp run (.parameter6 ⟨.inl ⟨⟨now, ip, _, entered, .inl ⟨full, settling, freed⟩, ticked⟩, group, said, op, framed⟩, refusal, parse, posing⟩ told))
    · obtain ⟨⟨_, _⟩, ticked, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, told, run⟩ := Library.bind_ok_inv run
      exact (IpOwedQuiet.tick cut time ticked).kept.trans (.lastIp run (.parameter6 ⟨.inl ⟨⟨now, ip, _, entered, .inr ⟨free, rfl⟩, ticked⟩, group, said, op, framed⟩, refusal, parse, posing⟩ told))

end StackGlue.Poll
