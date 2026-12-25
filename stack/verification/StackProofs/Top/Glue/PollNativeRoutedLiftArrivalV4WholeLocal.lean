import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4View
import StackProofs.Top.Glue.PollNativeRoutedLiftArrival
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4Icmp
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4Echo
import StackProofs.Top.Glue.PollNativeRoutedLiftHeader
import StackProofs.Top.Glue.PollNativeRoutedArrivalV4Redirect
import StackProofs.Top.Glue.PollAnyIpV4ArrivalTransport

/-! Native arrival of whole, malformed and unaddressed IPv4 packets at a local
routed state, with no log, so any relation that reads the state can use it. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV4 IpLayerV6 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

private theorem wholeBind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (run : x = ok a) (rest : f a = r) : (do let value ← x; f value) = r := by
  rw [run, bind_ok, rest]

section

variable {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
  {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
  {s : StackDriven.IpState R MB} {st : IpEvolvedState}

/-- The native address class of a parsed IPv4 packet for which nothing is taken in, and its
meaning. -/
theorem routed_v4_class {q : Whole.State} (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q) {p : Slice U8}
    {header : fictionet_proto_ip.ipv4.Header} (info : TakenPost p header)
    (plain : takenFor4 s.host (wire p.val) = {})
    (link : fictionet_interface_packets.LinkCast) :
    ∃ cast, v4.Host.addressed4 (ipMem R MB) s.host header.source header.destination link = ok cast ∧
      cast ≠ .Acquiring ∧
      (cast ≠ .Not ↔ Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link)) ∧
      (cast = .Ours ↔ Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) ∧
        IsLocal4 e4 header.destination ∧ link ≠ .Broadcast) ∧
      (cast = .Broadcast ↔ Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) ∧
        IsBcast4 e4 header.destination ∧ ¬ IsLocal4 e4 header.destination) ∧
      (cast = .Multicast ↔ V4MulticastArrival c e4 e6 g4 g6 link p header) := by
  have found := class4_hostTaking4 inv info link
  unfold hostTaking4 at found
  rw [plain, hostConfigTaking_none] at found
  have long : 20 ≤ (wire p.val).length := info.well_formed.1
  have destination : destination4 (wire p.val) = natBytes 4 header.destination.val :=
    slice4_word (by omega) info.destination_eq
  obtain ⟨cast, classRun, nonAcquiring, nonNot, ours, broadcast, multicast⟩ := found
  refine ⟨cast, classRun, nonAcquiring, nonNot, ?_, broadcast, ?_⟩
  · rw [ours, destination, local4_hostOf_iff]
  · refine multicast.trans ⟨fun ⟨ha, hg, hl, hs⟩ => ⟨ha, ?_, hg, hl, hs⟩, fun ⟨ha, _, hg, hl, hs⟩ => ⟨ha, hg, hl, hs⟩⟩
    rcases hg with allHosts | joined
    · rw [allHosts]; decide
    · exact (inv.cfgOk.groups4_ok header.destination joined).1

/-- An accepted whole packet goes straight to native delivery. -/
theorem routed_v4_whole_call {now : U64} {p : Slice U8} {link : fictionet_interface_packets.LinkCast}
    {header : fictionet_proto_ip.ipv4.Header} {cast : v4.Cast4} {host' : StackHost R MB}
    {a : layer.Arrival V4Up fictionet_interface_packets.Taken}
    (taken : v4.taken_ingress p = ok (some header)) (info : TakenPost p header) (whole : Whole4 (wire p.val))
    (classRun : v4.Host.addressed4 (ipMem R MB) s.host header.source header.destination link = ok cast)
    (accepted : cast ≠ .Not)
    (delivered : v4.deliver (ipMem R MB) s.host (callNow now) header { cast := cast, link := link } p = ok (a, host')) :
    v4.arrive (ipMem R MB) s (callNow now) link p = ok (a, { s with host := host' }) := by
  have noFrag : (header.more_fragments || (header.fragment_offset != 0#u16)) = false := by
    have noneMore := info.more_fragments_eq.trans whole.1
    have zero : header.fragment_offset = 0#u16 := UScalar.eq_of_val_eq (info.fragment_offset_eq.trans whole.2)
    simp [noneMore, zero]
  unfold v4.arrive
  rw [taken, bind_ok]
  dsimp only
  rw [classRun, bind_ok]
  refine wholeBind (match_cast_not cast accepted) ?_
  simp only [Bool.false_eq_true, ↓reduceIte, v4.is_fragment, noFrag, bind_ok, delivered]
  rfl

/-- One untimed receive that leaves the native state in place. -/
private theorem v4_receive_done (base : RoutedV4Base c₀ c e4 r4 r6 st) (ready : RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 s st.q)
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast) (t : Nat)
    (step : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q (.recv4 (wire p.val) (castOf link) .none) st.q) :
    RoutedV4Arrival c₀ c e4 e6 r4 r6 st.groups4 st.groups6 s st t now p link .Done s := by
  have ordinary : ¬ (Whole.Ev.recv4 (wire p.val) (castOf link) .none).Reconfig := by simp [Whole.Ev.Reconfig]
  exact .done (.untimed (base.normal (q := st.q) ready.inv.six ready.inv.gateway4 ready.inv.loopback ready.inv.timeout4 ordinary step) ordinary rfl) (.one rfl rfl rfl rfl) ready

theorem routed_v4_malformed_arrival (base : RoutedV4Base c₀ c e4 r4 r6 st)
    (ready : RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 s st.q)
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast) (t : Nat)
    (taken : v4.taken_ingress p = ok none) :
    v4.arrive (ipMem R MB) s (callNow now) link p = ok (.Done, s) ∧
      RoutedV4Arrival c₀ c e4 e6 r4 r6 st.groups4 st.groups6 s st t now p link .Done s := by
  obtain ⟨parsed, runTaken, decoded⟩ := ok_of_spec (taken_ingress_spec p)
  obtain rfl : parsed = none := Result.ok_injective (runTaken.symm.trans taken)
  refine ⟨(by unfold v4.arrive; rw [taken, bind_ok]), v4_receive_done base ready now p link t ?_⟩
  by_cases allowed : SourceRouteAllowed4 ipChoices (wire p.val)
  · exact ⟨Or.inl ⟨allowed,
      ⟨fun hc => decoded ⟨hc.left.left, hc.left.right.right.right, allowed⟩,
       fun hc => decoded ⟨hc.left.left, hc.left.right.left, allowed⟩⟩,
      fun hc => decoded ⟨hc.right.left, hc.right.right.right.right, allowed⟩,
      fun hf => absurd ⟨hf.left, hf.right.left, allowed⟩ decoded⟩, rfl⟩
  · exact ⟨Or.inr ⟨allowed, rfl⟩, rfl⟩

/-- An unaddressed packet is dropped, or delivered to an acquiring host. -/
theorem routed_v4_unaddressed_arrival (base : RoutedV4Base c₀ c e4 r4 r6 st)
    (ready : RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 s st.q)
    (now : U64) (entered : r4 = [] ∨ (callNow now).val ≤ s.host.now.val) (p : Slice U8) (link : fictionet_interface_packets.LinkCast) (t : Nat)
    (header : fictionet_proto_ip.ipv4.Header) (taken : v4.taken_ingress p = ok (some header))
    (info : TakenPost p header)
    (outside : ¬ Addressed4 (hostTaking4 c e4 e6 st.groups4 st.groups6 s.host (wire p.val)) (wire p.val) (castOf link)) :
    ∃ a s', v4.arrive (ipMem R MB) s (callNow now) link p = ok (a, s') ∧
      RoutedV4Arrival c₀ c e4 e6 r4 r6 st.groups4 st.groups6 s st t now p link a s' := by
  have inv := ready.inv
  obtain ⟨addresses, read, bound, same⟩ := inv.addr4
  have unaddressed : ¬ Addressed4 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) (castOf link) :=
    mt addressed4_wider outside
  obtain ⟨cast, classRun, _, accepted, _⟩ := class4_hostTaking4 inv info link
  obtain rfl : cast = .Not := by by_contra other; exact outside (accepted.mp other)
  obtain ⟨a, out, arrival⟩ := unaddressed4_arrive_spec (ipMem R MB) s header st.q c e4 e6 st.groups4 st.groups6
    addresses read bound same (by rw [inv.cfgEq]) inv.acquiring4 (callNow now) link p taken classRun unaddressed
  refine ⟨a, s, arrival.run, ?_⟩
  rcases arrival.outcome with ⟨rfl, rfl⟩ | ⟨u, rfl, readUp, packet⟩
  · exact v4_receive_done base ready now p link t arrival.step
  · have ordinary : ¬ (Whole.Ev.recv4 (wire p.val) (castOf link) out).Reconfig := by simp [Whole.Ev.Reconfig]
    have suffix : RoutedV4Suffix c₀ st s.host.now.val t [.evolved (.normal (.recv4 (wire p.val) (castOf link) out))]
        s.host.now.val st.q := .untimed (base.normal (q := st.q) inv.six inv.gateway4 inv.loopback inv.timeout4 ordinary arrival.step) ordinary rfl
    cases out with
    | none => cases u with | Upward value => cases value <;> exact False.elim readUp | _ => exact False.elim readUp
    | error _ _ =>
      rcases (step_recv4_facts arrival.step).receive with taken | rejected
      · exact False.elim taken.2.1
      · cases rejected.2
    | transport _ _ =>
      refine .up suffix (.one rfl rfl rfl rfl) ready readUp ?_ fun pr dg unit =>
        SentBy4.of_whole (pr := pr) info.well_formed (arrival.packet pr dg (congrArg _ unit)) pr dg rfl
      cases u with
      | ProbeDue _ _ => exact False.elim readUp
      | Upward value =>
        cases value with
        | Error _ _ => exact False.elim readUp
        | Transport proto dg =>
          obtain ⟨nonempty, version⟩ := packet proto dg rfl
          refine Or.inr ⟨proto, dg, rfl, nonempty, version, ?_⟩
          obtain ⟨_, from_, to_, _⟩ := readUp
          rcases (step_recv4_facts arrival.step).receive with ⟨_, received | acquired, _⟩ | rejected
          · exact absurd received.1.2.2.1 unaddressed
          · obtain ⟨⟨accepted, _⟩, _, _, _, same⟩ := acquired
            rw [same] at from_ to_
            refine .of_arrival inv entered (p := wire p.val) from_.symm to_.symm fun own => ?_
            rw [show (hostTaking4 c e4 e6 st.groups4 st.groups6 s.host (wire p.val)).local4 (destination4 (wire p.val)) = false
              from acquired4_not_local accepted outside] at own
            cases own
          · cases rejected.2

/-- What IP hands up for the whole transport datagram `p`: the datagram, its payload marked, and the record of
IP's rules. -/
structure HandsUp4 (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (p : Slice U8)
    (link : fictionet_interface_packets.LinkCast) (dg : fictionet_interface_datagrams.Datagram (Slice U8)) : Prop where
  packet : wire dg.packet.val = datagram4 (wire p.val)
  start : dg.start.val = v4HeaderLen (wire p.val)
  stop : dg.«end».val = v4TotalLength (wire p.val)
  cast : dg.link = link
  read : ∃ specific interfaces, Received4Read c e4 e6 g4 g6 (wire p.val) link dg specific interfaces

/-- IP hands up a whole addressed transport datagram and stays as it was, when nothing is taken in for it. -/
theorem routed_v4_transport_run {q : Whole.State} (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q) (now : U64) (p : Slice U8)
    (link : fictionet_interface_packets.LinkCast) (header : fictionet_proto_ip.ipv4.Header)
    (taken : v4.taken_ingress p = ok (some header)) (info : TakenPost p header)
    (plain : takenFor4 s.host (wire p.val) = {})
    (addressed : Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link))
    (whole : Whole4 (wire p.val)) (transport : v4Protocol (wire p.val) ≠ 1) :
    ∃ dg, v4.arrive (ipMem R MB) s (callNow now) link p = ok (.Up (.Upward (.Transport header.protocol dg)), s) ∧
      HandsUp4 c e4 e6 g4 g6 p link dg := by
  have cfg1280 := inv.cfgOk.at1280 (any := false)
  have infoAll := info
  obtain ⟨addresses, read, bound, same⟩ := inv.addr4
  obtain ⟨wellFormed, clean, _, _, head, total, tos, _, _, more, offset, _, protocol, src, dst⟩ := info
  obtain ⟨cast, classRun, nonAcquiring, accepted, ours, broadcast, _⟩ := routed_v4_class inv infoAll plain link
  have nonNot := accepted.mpr addressed
  have nonIcmp : header.protocol ≠ v4.ICMP := by
    intro icmp
    apply transport
    rw [← protocol, icmp]
    unfold v4.ICMP
    rfl
  have bounded : header.total_len.val ≤ p.length := by
    rw [total]
    exact wellFormed.fields.total_le_len.trans (wire_length p.val).le
  obtain ⟨packet, trim, packetVal, _⟩ := ok_of_spec (show
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p
        { «end» := header.total_len } ⦃ sl =>
          sl.val = p.val.slice 0 header.total_len.val ∧ sl.length = header.total_len.val ⦄ by
    step as ⟨sl, slVal, slLen⟩; exact ⟨slVal, slLen⟩)
  have packetWire : wire packet.val = datagram4 (wire p.val) := by
    rw [packetVal, total]; unfold datagram4; simp [List.slice, wire_take]
  obtain ⟨dg, delivery⟩ := datagram_spec (ipMem R MB) { c with mtu := 1280#usize, any_ip := false } e4 e6 g4 g6
    cfg1280 s.host addresses read bound same header cast link packet (wire p.val) wellFormed whole
    transport packetWire head total src dst tos nonNot nonAcquiring addressed ours broadcast
  obtain ⟨specific, interfaces, specificDest, interfaceAddresses, reads⟩ := delivery.received
  have delivered : v4.deliver (ipMem R MB) s.host (callNow now) header { cast := cast, link := link } p =
      ok (.Up (.Upward (.Transport header.protocol dg)), s.host) := by
    unfold v4.deliver
    simp only [nonIcmp, ↓reduceIte, trim, bind_ok, delivery.run]
  exact ⟨dg, routed_v4_whole_call taken infoAll whole classRun nonNot delivered,
    by rw [delivery.packet_eq, packetWire], delivery.start_eq, delivery.end_eq, delivery.link_eq,
    specific, interfaces, specificDest, interfaceAddresses, reads⟩

/-- A whole addressed transport datagram goes up with the state in place, when nothing is taken
in for it. -/
theorem routed_v4_transport_arrival (base : RoutedV4Base c₀ c e4 r4 r6 st)
    (ready : RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 s st.q)
    (now : U64) (entered : r4 = [] ∨ (callNow now).val ≤ s.host.now.val) (p : Slice U8) (link : fictionet_interface_packets.LinkCast) (t : Nat)
    (header : fictionet_proto_ip.ipv4.Header) (taken : v4.taken_ingress p = ok (some header))
    (info : TakenPost p header)
    (plain : takenFor4 s.host (wire p.val) = {})
    (addressed : Addressed4 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) (castOf link))
    (whole : Whole4 (wire p.val)) (transport : v4Protocol (wire p.val) ≠ 1) :
    ∃ a s', v4.arrive (ipMem R MB) s (callNow now) link p = ok (a, s') ∧
      RoutedV4Arrival c₀ c e4 e6 r4 r6 st.groups4 st.groups6 s st t now p link a s' := by
  let cfg := hostOf c e4 e6 st.groups4 st.groups6
  have inv := ready.inv
  have wellFormed := info.well_formed
  obtain ⟨dg, run, packetWire, -, -, -, specific, interfaces, readback⟩ :=
    routed_v4_transport_run inv now p link header taken info plain addressed whole transport
  let up : fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)) := .Upward (.Transport header.protocol dg)
  let record := received4 cfg (wire p.val) (castOf link) specific interfaces
  let out : FictionetSpec.Ip.Host.Upward := .transport (v4Protocol (wire p.val)) record
  have step : Whole.Step cfg ipChoices st.q (.recv4 (wire p.val) (castOf link) out) st.q :=
    ⟨Or.inl ⟨taken_source_route_allowed taken, Or.inl (Recv4TransportFields.spec {
      accepted := ⟨wellFormed, whole, addressed, info.clean⟩, protocol_eq := rfl, protocol_ne_icmp := transport
      upper := by simp [cfg, hostOf, RfcFormIpReading.ipHostOf, transport]
      dest_spec := specific, interfaces := interfaces, spec_dest := readback.spec_dest
      interface_addresses := readback.interface_addresses, received := rfl }),
      fun icmp => transport icmp.1, fun frag => absurd whole frag.2.2.2⟩, rfl⟩
  have readUp : ReadUp4 up (.upward out) := ⟨info.protocol_eq, readback.read⟩
  have parts := datagram4_header_eq (wire p.val) wellFormed
  have positive : 0 < dg.packet.length := by
    have headerFits := wellFormed.fields.header_le_total
    have ihl := wellFormed.fields.ihl_ge_5
    have length := parts.length_eq
    rw [← packetWire, wire_length] at length
    rw [Slice.length, length]
    omega
  have version : byteAt (wire dg.packet.val) 0 / 16 = 4 := by
    rw [packetWire]
    exact parts.well_formed.fields.version_4
  have ordinary : ¬ (Whole.Ev.recv4 (wire p.val) (castOf link) out).Reconfig := by simp [Whole.Ev.Reconfig]
  exact ⟨.Up up, s, run,
    .up (.untimed (base.normal (q := st.q) inv.six inv.gateway4 inv.loopback inv.timeout4 ordinary step) ordinary rfl) (.one rfl rfl rfl rfl) ready readUp
      (Or.inr ⟨header.protocol, dg, rfl, positive, version, by
        rw [packetWire]
        refine .of_arrival inv entered (p := wire p.val) parts.source_bytes parts.destination_bytes fun _ =>
          handed4_of_accepted wellFormed info.clean transport (link := castOf link) ?_
        unfold hostTaking4
        rw [plain, hostConfigTaking_none]; exact addressed⟩) (.of_whole wellFormed packetWire)⟩

/-- A whole transport datagram to an address only taken in goes up with the state in place. -/
theorem routed_v4_transport_taken_arrival (base : RoutedV4Base c₀ c e4 r4 r6 st)
    (ready : RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 s st.q)
    (now : U64) (entered : r4 = [] ∨ (callNow now).val ≤ s.host.now.val) (p : Slice U8) (link : fictionet_interface_packets.LinkCast) (t : Nat)
    (header : fictionet_proto_ip.ipv4.Header) (taken : v4.taken_ingress p = ok (some header))
    (info : TakenPost p header) {d : U32} (named : (takenFor4 s.host (wire p.val)).v4 = some d)
    (addressed : Addressed4 (hostTaking4 c e4 e6 st.groups4 st.groups6 s.host (wire p.val)) (wire p.val) (castOf link))
    (whole : Whole4 (wire p.val)) (transport : v4Protocol (wire p.val) ≠ 1) :
    ∃ a s', v4.arrive (ipMem R MB) s (callNow now) link p = ok (a, s') ∧
      RoutedV4Arrival c₀ c e4 e6 r4 r6 st.groups4 st.groups6 s st t now p link a s' := by
  have inv := ready.inv
  let cfg := hostTaking4 c e4 e6 st.groups4 st.groups6 s.host (wire p.val)
  obtain ⟨classRun, unicast⟩ := class4_taken inv info named addressed
  have nonIcmp : header.protocol ≠ v4.ICMP := fun icmp => transport (by
    rw [← info.protocol_eq, icmp]; unfold v4.ICMP; rfl)
  have bounded : header.total_len.val ≤ p.length := by
    rw [info.total_len_eq]
    exact info.well_formed.fields.total_le_len.trans (wire_length p.val).le
  obtain ⟨packet, trim, packetVal, _⟩ := ok_of_spec (show
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p
        { «end» := header.total_len } ⦃ sl =>
          sl.val = p.val.slice 0 header.total_len.val ∧ sl.length = header.total_len.val ⦄ by
    step as ⟨sl, slVal, slLen⟩; exact ⟨slVal, slLen⟩)
  have packetWire : wire packet.val = datagram4 (wire p.val) := by
    rw [packetVal, info.total_len_eq]; unfold datagram4; simp [List.slice, wire_take]
  obtain ⟨dg, specific, interfaces, run, packetEq, specificOk, listed, read⟩ :=
    native_datagram_taken inv info named addressed unicast whole transport packetWire
  let up : fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)) := .Upward (.Transport header.protocol dg)
  let out : FictionetSpec.Ip.Host.Upward :=
    .transport (v4Protocol (wire p.val)) (received4 cfg (wire p.val) (castOf link) specific interfaces)
  have delivered : v4.deliver (ipMem R MB) s.host (callNow now) header { cast := .Ours, link := link } p =
      ok (.Up up, s.host) := by
    unfold v4.deliver
    simp only [nonIcmp, ↓reduceIte, trim, bind_ok, run]
    rfl
  have step : Whole.Step cfg ipChoices st.q (.recv4 (wire p.val) (castOf link) out) st.q :=
    ⟨Or.inl ⟨taken_source_route_allowed taken, Or.inl (Recv4TransportFields.spec {
      accepted := ⟨info.well_formed, whole, addressed, info.clean⟩, protocol_eq := rfl, protocol_ne_icmp := transport
      upper := by simp [cfg, hostTaking4, hostConfigTaking, hostOf, RfcFormIpReading.ipHostOf, transport]
      dest_spec := specific, interfaces := interfaces, spec_dest := specificOk
      interface_addresses := listed, received := rfl }),
      fun icmp => transport icmp.1, fun frag => absurd whole frag.2.2.2⟩, rfl⟩
  have positive : 0 < dg.packet.length := by
    have headerFits := info.well_formed.fields.header_le_total
    have ihl := info.well_formed.fields.ihl_ge_5
    have length := (datagram4_header_eq (wire p.val) info.well_formed).length_eq
    have packetLen : packet.length = v4TotalLength (wire p.val) := by
      rw [← length, ← packetWire]
      exact (wire_length packet.val).symm
    rw [packetEq, packetLen]
    omega
  have version : byteAt (wire dg.packet.val) 0 / 16 = 4 := by
    rw [packetEq, packetWire]
    exact (datagram4_header_eq (wire p.val) info.well_formed).well_formed.fields.version_4
  have ordinary : ¬ (Whole.Ev.recv4 (wire p.val) (castOf link) out).Reconfig := by simp [Whole.Ev.Reconfig]
  have reads := arrivalEv4_reads (c₀ := c₀) (.recv4 (wire p.val) (castOf link) out) s.host.now
    (takenFor4 s.host (wire p.val)) none
  exact ⟨.Up up, s, routed_v4_whole_call taken info whole classRun (by nofun) delivered,
    .up (.untimed (base.arrival ready ordinary info.well_formed.1 (fun _ is => (Option.some.inj is).symm) step)
      (arrivalEv4_preservesSix ordinary _ _ _) (reads.2.2.2.2.trans rfl))
      (.one (reads.1.trans rfl) (reads.2.1.trans rfl) (reads.2.2.1.trans rfl) (reads.2.2.2.1.trans rfl)) ready
      ⟨info.protocol_eq, read⟩ (Or.inr ⟨header.protocol, dg, rfl, positive, version, by
        have parts := datagram4_header_eq (wire p.val) info.well_formed
        rw [packetEq, packetWire]
        exact .of_arrival inv entered (p := wire p.val) parts.source_bytes parts.destination_bytes fun _ =>
          handed4_of_accepted info.well_formed info.clean transport addressed⟩)
      (.of_whole info.well_formed (packetEq ▸ packetWire))⟩

end

#print axioms routed_v4_class
#print axioms routed_v4_whole_call
#print axioms routed_v4_malformed_arrival
#print axioms routed_v4_unaddressed_arrival
#print axioms routed_v4_transport_arrival
#print axioms routed_v4_transport_taken_arrival

end StackGlue.Poll
