import IpLayer.Top.Runs.Routed
import StackProofs.Acceptance.Sent
import StackProofs.Top.Accept.ErrorsInside
import StackProofs.Top.Accept.HandsBack
import StackProofs.Top.Accept.HeardInFrames
import StackProofs.Top.Accept.MessagesWire
import StackProofs.Top.Accept.Outside
import StackProofs.Top.Accept.ReadsStored
import StackProofs.Top.Accept.SettingsKept
import StackProofs.Top.Accept.SynInFrame
import StackProofs.Top.Glue.FromInside

/-! # What TCP hears from inside the host went there from the other end

A segment that an event inside the host handed TCP for a flow arrived in a packet that an event before it sent there
(`Crossed.left_of_up`). That packet has no options and no extension headers, so the text's own readers find the other end's segment
in it (`comes_back`). -/

open Aeneas Aeneas.Std Result fictionet_core
open fictionet_layer_ip IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host
open RfcFormIpReading (ipWire ipReadDg4 ipReadDg6)
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpTop (CameFor)

set_option autoImplicit false

namespace StackAccept

variable {flow : Flow} {dg : fictionet_interface_datagrams.Datagram (Slice U8)} {n : U8} {r : Received} {packet : List U8}
  {K : TcpProtoSpec.Bytes → Prop}

theorem wireOf_tcpToAddr (a : addresses.Address) : wireOf (tcpToAddr a) = RfcFormIpReading.ipAddrOf a := by
  cases a with
  | V4 octets => exact IpLayerWire.u32_from_be_bytes_wire octets
  | V6 octets => exact IpLayerWire.u128_from_be_bytes_wire octets

/-- The addresses and the ports of a segment for the flow. -/
private theorem ends_of_came {octets : List U8} (port : flow.pair.remoteSocket.port ≠ 0)
    (same : slice (ipWire dg.packet.val) dg.start.val (dg.end.val - dg.start.val) = ipWire octets)
    (came : CameFor flow.pair (tcpReading.below [] (.record (.Upward (.Transport n dg)))) K) :
    tcpDgSource dg.endpoints = tcpToAddr flow.remote.address ∧ tcpDgDestination dg.endpoints = tcpToAddr flow.source ∧
      word octets 0 = flow.remote.port.val ∧ word octets 2 = flow.port.val ∧ K (tcpOcts octets) := by
  have small {a : Nat} {b : U16} (less : a < 65536) (is : UInt16.ofNat a = UInt16.ofNat b.val) : a = b.val := by
    have := congrArg UInt16.toNat is
    have := b.hBounds
    simp only [UInt16.toNat_ofNat', Nat.reducePow] at *
    scalar_tac
  simp only [CameFor, tcpReading] at came
  simp only [TcpTop.arrivedFor, Flow.pair, TcpTop.askedPair, Lookup.Pair.mk.injEq, Lookup.Socket.mk.injEq] at came
  obtain ⟨⟨⟨to_, portTo⟩, from_, portFrom⟩, like⟩ := came
  refine ⟨from_, to_, ?_⟩
  split at portFrom
  · rename_i inside
    have is : dg.packet.val.slice dg.start.val dg.end.val = octets :=
      ipWire_inj (by rw [← same]; simp [List.slice, slice])
    rw [ite_eq_left inside, is] at like
    rw [ite_eq_left inside, is, (header_reads octets).2.1] at portTo
    rw [is, (header_reads octets).1] at portFrom
    exact ⟨small (word_lt ..) portFrom, small (word_lt ..) portTo, like⟩
  · exact absurd portFrom.symm port

/-- An address field holds the address that TCP's rules read there. -/
private theorem field_of_address {a : addresses.Address} {b : AddressesRoutes.Address} {at_ long : Nat} (same : b = tcpToAddr a)
    (reads : wireOf b = slice (ipWire packet) at_ long) : (packet.drop at_).take long = octetsOf a := by
  subst same
  rw [wireOf_tcpToAddr] at reads
  refine ipWire_inj (Eq.trans ?_ (reads.symm.trans (by cases a <;> rfl)))
  simp [slice]

private theorem comes_back4 (port : flow.pair.remoteSocket.port ≠ 0) (reads : ipReadDg4 dg r) (plain : Simple4 (ipWire packet))
    (source : r.source = source4 (ipWire packet)) (destination : r.destination = destination4 (ipWire packet))
    (bytes : r.bytes = payload4 (ipWire packet)) (tcp : v4Protocol (ipWire packet) = 6)
    (came : CameFor flow.pair (tcpReading.below [] (.record (.Upward (.Transport n dg)))) K) :
    ComesBack packet flow ∧ K (tcpOcts (segmentIn (isV6 flow.remote.address) packet)) := by
  obtain ⟨from_, to_, -, octets, -, -, -, -, -, -, -, -, ⟨s, d, is⟩, -, wire_, -⟩ := reads
  rw [is] at wire_
  obtain ⟨-, natSource, natDestination, -⟩ := wire_
  have size := plain.size
  rw [ipWire_length] at size
  have segment : payload4 (ipWire packet) = ipWire (segmentIn false packet) := by
    simp only [segmentIn, Bool.false_eq_true, ↓reduceIte, ipWire_drop, payload4, slice, v4Ihl, byteAt_ipWire, size]
    exact List.take_of_length_le (by simp)
  obtain ⟨sender, receiver, source_, destination_, like⟩ := ends_of_came port (octets.symm.trans (bytes.trans segment)) came
  rw [is] at sender receiver
  have four : isV6 flow.remote.address = false := by
    cases there : flow.remote.address <;> [rfl; (rw [there] at sender; cases sender)]
  rw [four]
  refine ⟨?_, like⟩
  unfold ComesBack
  simp only [four, Bool.false_eq_true, ↓reduceIte]
  exact ⟨⟨by rw [← byteAt_ipWire]; exact tcp, field_of_address sender (natSource.trans (from_.symm.trans source)),
    field_of_address receiver (natDestination.trans (to_.symm.trans destination))⟩, source_, destination_⟩

private theorem comes_back6 (port : flow.pair.remoteSocket.port ≠ 0) (reads : ipReadDg6 dg r)
    (size : limit6 (ipWire packet) = packet.length)
    (source : r.source = source6 (ipWire packet)) (destination : r.destination = destination6 (ipWire packet))
    (bytes : r.bytes = slice (ipWire packet) 40 (limit6 (ipWire packet) - 40)) (tcp : v6NextHeader (ipWire packet) = 6)
    (came : CameFor flow.pair (tcpReading.below [] (.record (.Upward (.Transport n dg)))) K) :
    ComesBack packet flow ∧ K (tcpOcts (segmentIn (isV6 flow.remote.address) packet)) := by
  obtain ⟨from_, to_, -, octets, -, -, -, -, -, -, -, -, ⟨s, d, is⟩, -, -, wire_, -⟩ := reads
  rw [is] at wire_
  obtain ⟨-, natSource, natDestination, -⟩ := wire_
  have segment : slice (ipWire packet) 40 (limit6 (ipWire packet) - 40) = ipWire (segmentIn true packet) := by
    simp only [segmentIn, ↓reduceIte, ipWire_drop, slice, size]
    exact List.take_of_length_le (by simp)
  obtain ⟨sender, receiver, source_, destination_, like⟩ := ends_of_came port (octets.symm.trans (bytes.trans segment)) came
  rw [is] at sender receiver
  have six : isV6 flow.remote.address = true := by cases there : flow.remote.address <;> [(rw [there] at sender; cases sender); rfl]
  rw [six]
  refine ⟨?_, like⟩
  unfold ComesBack
  simp only [six, ↓reduceIte]
  exact ⟨⟨by rw [← byteAt_ipWire]; exact tcp, field_of_address sender (natSource.trans (from_.symm.trans source)),
    field_of_address receiver (natDestination.trans (to_.symm.trans destination))⟩, source_, destination_⟩

open StackGlue.Poll in
/-- **A segment for the flow that came inside the host is in a packet that went there from the other end**, at the same time. -/
theorem comes_back {c₀ : fictionet_layer_ip.Config} {e4₀ g4 g6 six₀} {log : List IpNativeRoutedEv} {last : IpEvolvedState}
    {was : Turning} (runs : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log last) (crossed : StackGlue.Poll.Crossed c₀ log was)
    (port : flow.pair.remoteSocket.port ≠ 0) {now : Nat} {ev : Whole.Ev} {taken : TakenAddress} {u : Whole.Up}
    (there : .inHost now ev taken ∈ log) (up : u ∈ ipEvolvedUp c₀ (.normal ev))
    (reads : RfcFormIpReading.ipReading.up (.record (.Upward (.Transport fictionet_layer_tcp.PROTOCOL dg))) u)
    (came : CameFor flow.pair (tcpReading.below [] (.record (.Upward (.Transport n dg)))) K) :
    ∃ ev taken f packet, .inHost now ev taken ∈ log ∧ ipEvolvedDown c₀ (.normal ev) = [.frame f] ∧ f.bytes = ipWire packet ∧
      ComesBack packet flow ∧ K (tcpOcts (segmentIn (isV6 flow.remote.address) packet)) := by
  have tcp_ : fictionet_layer_tcp.PROTOCOL.val = 6 := by unfold fictionet_layer_tcp.PROTOCOL; rfl
  cases u with
  | upward out => ?_
  | _ => exact reads.elim
  cases out with
  | transport n' r => ?_
  | _ => exact reads.elim
  obtain ⟨rfl, reads⟩ := reads
  rw [tcp_] at up
  obtain ⟨f, ⟨ev', taken', sent, down, plain, -⟩, below⟩ := crossed.left_of_up there up rfl
  obtain ⟨packet, wire_⟩ : ∃ packet, ipWire packet = f.bytes := ⟨_, ipWire_toWire _⟩
  refine ⟨ev', taken', f, packet, sent, down, wire_.symm, ?_⟩
  obtain ⟨_, _, rfl⟩ := List.append_of_mem there
  rw [List.append_cons] at runs
  obtain ⟨_, runs⟩ := runs_prefix runs
  obtain ⟨_, -, step⟩ := ipNativeRoutedRuns_snoc_inv runs
  obtain ⟨_, _, move, -⟩ := step.inside
  have step := move.step
  have long (a : Nat) (bytes : List UInt8) (short : bytes.length ≤ 4) : natBytes 16 a ≠ bytes := fun same => by
    have := congrArg List.length same
    simp only [IpLayerWire.length_natBytes] at this
    omega
  cases ev with
  | recv4 p link out =>
    cases out with
    | transport =>
      cases List.mem_singleton.mp up
      obtain ⟨⟨-, ⟨accepted, tcp, -, -, _, _, -, -, is⟩ | ⟨-, no, -⟩, -⟩ | ⟨-, no⟩, -⟩ := step
      rotate_left
      · cases no
      · cases no
      have there : Whole.Below.input (.ipv4 p link) = arrivalOf f := List.singleton_injective below
      unfold arrivalOf at there
      split at there <;> cases there
      rw [← wire_] at plain accepted tcp is
      have plain := plain.resolve_right fun ⟨_, six⟩ => absurd (accepted.1.2.1.symm.trans six.formed.2.1) (by decide)
      have source : r.source = source4 (ipWire packet) := congrArg (·.source) is
      refine comes_back4 port (reads.resolve_right fun six => ?_) plain source (congrArg (·.destination) is)
        (congrArg (·.bytes) is) tcp.symm came
      obtain ⟨from_, -, -, -, -, -, -, -, -, -, -, -, ⟨_, _, ends⟩, -, -, there, -⟩ := six
      rw [ends] at there
      exact long _ _ (by simp [source4, slice]) (there.2.1.trans (from_.symm.trans source))
    | _ => first | exact nomatch List.mem_singleton.mp up | cases up
  | recv6 p group out =>
    cases out with
    | transport =>
      cases List.mem_singleton.mp up
      obtain ⟨⟨⟨position, accepted, -, -, -, -, _, _, -, -, is⟩, -⟩ | ⟨-, no, -⟩, -⟩ := step
      swap
      · cases no
      have there : Whole.Below.input (.ipv6 p group) = arrivalOf f := List.singleton_injective below
      unfold arrivalOf at there
      split at there <;> cases there
      rw [← wire_] at plain accepted is
      obtain ⟨n, plain⟩ := plain.resolve_left fun four => absurd (four.formed.2.1.symm.trans accepted.1.2.1) (by decide)
      obtain ⟨rfl, rfl⟩ := plain.accepted accepted
      have source : r.source = source6 (ipWire packet) := congrArg (·.source) is
      refine comes_back6 port (reads.resolve_left fun four => ?_) (plain.size.trans (ipWire_length _)) source
        (congrArg (·.destination) is) (congrArg (·.bytes) is) plain.next came
      obtain ⟨from_, -, -, -, -, -, -, -, -, -, -, -, ⟨_, _, ends⟩, -, there, -⟩ := four
      rw [ends] at there
      have lengths := congrArg List.length (there.2.1.trans (from_.symm.trans source))
      have := accepted.1.1
      simp only [IpLayerWire.length_natBytes, source6, slice, List.length_take, List.length_drop] at lengths
      omega
    | _ => first | exact nomatch List.mem_singleton.mp up | cases up
  | icmp4 _ _ _ out =>
    obtain ⟨-, -, got, -⟩ := step
    cases out with
    | transport => exact got.elim
    | _ => first | exact nomatch List.mem_singleton.mp up | cases up
  | icmp6 _ _ _ out act =>
    obtain ⟨got, -⟩ := step
    cases out with
    | transport => cases act <;> first | exact got.elim | cases got
    | _ => first | exact nomatch List.mem_singleton.mp up | cases up
  | frag4 | discardOverlap4 | reject6 | frag6 | refused => cases up
  | _ =>
    first
      | cases below
      | have is := List.singleton_injective below
        unfold arrivalOf at is
        split at is <;> cases is

open StackGlue.Poll in
/-- **While nothing of the other end of a dial went inside the host**, no event inside the host hands TCP anything for the dial. -/
theorem Outside.not_handed {p : PublicProfile} {after : p.State} {m next : PublicModel p} {seen : List (PublicObservation p)}
    {s : Settings} {records : Records} {d : Dial} (outside : Outside s records d K) (of_ : records.ipLog = next.ipLog)
    (settings : s.ip = next.base.ipCfg) (there : PublicReached p after next) (follows : m.Follows seen next)
    (port : d.toFlow.pair.remoteSocket.port ≠ 0)
    (early : ∀ now ev taken, .inHost now ev taken ∈ PublicObservation.ipSteps seen → msOf d.now ≤ now) :
    ¬ HandedInside m.base.ipCfg (PublicObservation.ipSteps seen) d.toFlow.pair K := by
  rintro ⟨now, ev, taken, x, u, among, up, reads, protocol, came⟩
  have whole := follows.ipLog ▸ List.mem_append_right m.ipLog among
  obtain ⟨_, _, _, _, _, _, at_⟩ := StackAcceptJoin.reached_ip there
  rw [← follows.base] at up
  rcases x with (⟨_, _⟩ | _) | _
  · obtain rfl := Library.ok_inj protocol
    obtain ⟨_, _, _, _, sent, down, wire_, back⟩ := comes_back at_.runsInit at_.control.crossed port whole up reads came
    exact outside ⟨_, of_ ▸ sent, now, _, _, _, _, rfl, early _ _ _ among, settings ▸ down, wire_, back⟩
  · exact no_hard_error_inside at_.runsInit at_.control.crossed (hands_no_tcp_back there) whole up reads protocol came
  · exact came

end StackAccept
