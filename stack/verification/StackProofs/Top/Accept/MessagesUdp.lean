import StackProofs.Top.Accept.MessagesHop
import StackProofs.Top.Accept.MessagesRefusal
import StackProofs.Top.Accept.MessagesUdpWire
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4WholeLocal
import RfcFormUdpReading
import Udp.Spec.HostSpec

/-! # What UDP reads of a plain packet that IP hands up

`udp_reads`: UDP's rules accept the datagram of a plain packet with a right length and a right checksum, or none, and
no rule forbids an ICMP error about it (RFC 1122 3.2.2). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host
open RfcFormIpReading (ipWire)
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128} {most : Nat} {p : Slice U8}

/-- An address of a single host, as UDP reads its octets. -/
theorem udp_single_host {n : Nat} (some_ : n / 2 ^ 24 ≠ 0) (outside : n / 2 ^ 24 ≠ 127) (low : n / 2 ^ 24 < 224)
    (four : (natBytes 4 n).length = 4) :
    let a := Udp.Host.Address.v4 (natBytes 4 n) four
    a.groupAddress = false ∧ a.loopback = false ∧ a.zero = false ∧ a.classE = false ∧ a.octets.head? ≠ some 0 ∧
      ((natBytes 4 n).headD 0).toNat < 224 := by
  have octets : natBytes 4 n = UInt8.ofNat (n / 2 ^ 24) :: (natBytes 4 n).tail := by
    simp [natBytes, List.range_succ]
    congr 1
    omega
  have first : (UInt8.ofNat (n / 2 ^ 24)).toNat = n / 2 ^ 24 := by
    simpa using by omega
  generalize UInt8.ofNat (n / 2 ^ 24) = head at octets first
  generalize (natBytes 4 n).tail = rest at octets
  generalize natBytes 4 n = all at four octets
  subst octets
  have apart : ∀ k : Nat, k < 256 → n / 2 ^ 24 ≠ k → head ≠ UInt8.ofNat k := by
    rintro k small other rfl
    exact other (by simpa [Nat.mod_eq_of_lt small] using first.symm)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Udp.Host.Address.groupAddress, Udp.Host.Address.multicast, Udp.Host.Address.limitedBroadcast,
      Udp.Host.Address.loopback, Udp.Host.Address.zero, Udp.Host.Address.classE, Udp.Host.Address.octets, first]
  · omega
  · exact apart 127 (by decide) outside
  · omega
  · omega
  · exact apart 0 (by decide) some_
  · omega

/-- What IP hands up for a packet it takes that carries no ICMP message is the packet, addressed to this host alone. -/
theorem hands_plain (plain : TakenPacket (netsOf e4) p.val) {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    (up : HandsUp4 c e4 e6 g4 g6 p .Unicast dg) :
    dg.packet.val = p.val ∧ dg.start.val = 20 ∧ dg.«end».val = p.val.length ∧
      dg.endpoints = .V4 (wordAt p.val 12) (wordAt p.val 16) := by
  have packet : dg.packet.val = p.val := ipWire_inj (up.packet.trans (datagram_plain plain))
  obtain ⟨_, _, read⟩ := up.read
  obtain ⟨source, destination, ends⟩ := read.read.fields.endpoints
  obtain ⟨here, -⟩ := read.read.fields.wire
  rw [ends, packet] at here
  obtain ⟨-, from_, to_, -⟩ := here
  obtain ⟨src, dst⟩ := addresses_wire plain.least
  refine ⟨packet, up.start.trans (headerLen_plain plain.first), up.stop.trans ?_, ends.trans ?_⟩
  · rw [show wire p.val = ipWire p.val from rfl, v4TotalLength, be16_ipWire, plain.total]
  · rw [UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) (from_.trans (src.trans (by rw [wordAt_val])))),
      UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) (to_.trans (dst.trans (by rw [wordAt_val]))))]

theorem udp_reads (ok : RoutedConfigOk c e4 e6 g4 g6) (plain : PlainPacket (netsOf e4) most p.val) (least : 28 ≤ p.val.length)
    (length : word p.val 24 = p.val.length - 20)
    (sum : word p.val 26 = 0 ∨
      (sum16 ((p.val.drop 12).take 8) + 17 + (p.val.length - 20) + sum16 (p.val.drop 20)) % 65535 = 0)
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)} (up : HandsUp4 c e4 e6 g4 g6 p .Unicast dg) :
    dg.specific ≠ .Acquiring ∧ (∀ proto, Udp.Host.udpArrivalEvidence (.Upward (.Transport proto dg))) ∧
    ∃ ctx d, (Udp.Host.udpArrivalOf dg).ctx {} = some ctx ∧
      Udp.Receive ctx (Udp.Host.udpArrivalOf dg).bytes (.accept d) ∧ d.dstPort = word p.val 22 ∧
      ¬ Udp.Host.IcmpErrorForbidden (Udp.Host.udpArrivalOf dg) ctx.addrs := by
  obtain ⟨packet, start, stop, ends⟩ := hands_plain plain.taken up
  obtain ⟨specific, interfaces, read⟩ := up.read
  have fields := read.read.fields
  have here := plain_held plain.taken
  obtain ⟨notAll, low, some_, notLoop⟩ := local4_facts _ e4 e6 g4 g6 (ok.at1280 (any := false)) _ here
  obtain ⟨zero, loop, below, -⟩ := plain.2.2.2.2.2.2.2.2.2
  rw [wordAt_val] at low some_ notLoop
  obtain ⟨src, dst⟩ := addresses_wire plain.2.2.2.1
  have narrow : dg.directed_broadcast = false := by
    rw [← fields.directed_broadcast_eq]
    change ((hostOf c e4 e6 g4 g6).broadcast4 (destination4 (ipWire p.val)) || zero4 (destination4 (ipWire p.val))) = false
    rw [dst, plain_no_broadcast ok plain.taken _ (by simp), Bool.false_or, ← wordAt_val, Bool.eq_false_iff, Ne, zero4_natBytes]
    exact fun none_ => notAll (.inr (.inl none_))
  have toUs : broadcastTo4 (hostOf c e4 e6 g4 g6) (natBytes 4 (wordAt p.val 16).val) = false :=
    Bool.eq_false_iff.mpr (mt (broadcastTo4_hostOf_iff c e4 e6 g4 g6 _).mp notAll)
  have class_ : dg.source_class = .Unicast := by
    obtain ⟨-, -, reads, -⟩ := fields.wire
    rw [ends, ← fields.source_directed_broadcast_eq, ← fields.source_anycast_eq] at reads
    change fictionet_interface_datagrams.DatagramEndpoints.source_class _
      ((hostOf c e4 e6 g4 g6).broadcast4 (source4 (ipWire p.val))) false = _ at reads
    rw [src, plain_no_broadcast ok plain.taken _ (by simp), IpLayerWireFacts.source_class4_unicast _ _
      (by rw [wordAt_val]; omega) (by rw [wordAt_val]; omega), wordAt_val, ite_eq_right zero] at reads
    exact (Library.ok_inj reads).symm
  have own : dg.specific ≠ .Acquiring := fun acquiring => by
    have named := read.spec_dest
    have reads : specific = specOf _ dg.specific := fields.specific_eq
    rw [reads, acquiring] at named
    unfold SpecDest specOf at named
    rw [show destination4 (wire p.val) = _ from dst, ← wordAt_val, toUs, Bool.eq_false_iff.mpr
      (mt (multicast4_natBytes _).mp (by rw [wordAt_val]; omega))] at named
    simp at named
  have four : ∀ n, (natBytes 4 n).length = 4 := fun n => by simp [natBytes]
  have octets : ∀ x : U32, Udp.Host.udpOcts (core.num.U32.to_be_bytes x).val = natBytes 4 x.val := u32_to_be_bytes_wire
  obtain ⟨dstGroup, -, -, -, -, dstLow⟩ := udp_single_host some_ notLoop (by omega) (four (long p.val 16))
  obtain ⟨srcGroup, srcLoop, srcZero, srcE, srcFirst, -⟩ := udp_single_host zero loop below (four (long p.val 12))
  have dstAll : natBytes 4 (long p.val 16) ≠ [255, 255, 255, 255] := fun all => by rw [all] at dstLow; simp at dstLow
  have pair : ipWire ((p.val.drop 12).take 4) = natBytes 4 (long p.val 12) ∧
      ipWire ((p.val.drop 16).take 4) = natBytes 4 (long p.val 16) := by
    rw [← src, ← dst, ipWire_take, ipWire_take, ipWire_drop, ipWire_drop]
    exact ⟨rfl, rfl⟩
  obtain ⟨arrival, reads⟩ : ∃ a, a = Udp.Host.udpArrivalOf dg := ⟨_, rfl⟩
  have facts : arrival.source = natBytes 4 (long p.val 12) ∧ arrival.destination = natBytes 4 (long p.val 16) ∧
      arrival.specificDestination = some (natBytes 4 (long p.val 16)) ∧ arrival.bytes = ipWire (p.val.drop 20) ∧
      arrival.directedBroadcast = false ∧ arrival.link = .unicast ∧ arrival.sourceDirectedBroadcast = false := by
    have upper := Nat.not_le.mpr dstLow
    subst reads
    simp only [Udp.Host.udpArrivalOf, ends, Udp.Host.udpEndpointIsV6, Udp.Host.udpEndpointOctets, octets, wordAt_val,
      narrow, class_, up.cast, dstAll, upper, start, stop, packet, Slice.length]
    simp [List.slice, show 20 ≤ p.val.length by omega]
    rw [List.take_of_length_le (by simp), ← ipWire_drop]
    rfl
  obtain ⟨from_, to_, named, bytes, wide, link, directed⟩ := facts
  have at_ : arrival.ctx {} = some (arrival.ctxAt {} (.v4 _ _ (four (long p.val 12)) (four (long p.val 16)))) := by
    simp [Udp.Host.Arrival.ctx, Udp.Host.Arrival.addrs, Udp.Host.ipAddrsOf, from_, to_, four]
  have words : (p.val.drop 12).take 4 ++ (p.val.drop 16).take 4 = (p.val.drop 12).take 8 := by
    rw [show 8 = 4 + 4 from rfl, List.take_add, List.drop_drop]
  obtain ⟨d, accepted, port⟩ := udp_accepts (ctx := arrival.ctxAt {} (.v4 _ _ (four (long p.val 12)) (four (long p.val 16))))
    (b := p.val.drop 20) rfl pair.1 pair.2
    (by simp [Udp.Host.Arrival.ctxAt, Udp.Host.InvalidSource, Udp.Host.addressInvalidAsSource, Udp.Host.srcOf, srcGroup,
      srcLoop, Udp.Host.Arrival.sourceFacts, directed]) rfl
    (by simp [Udp.SpecificDestinationValid, Udp.Host.Arrival.ctxAt, wide, dstAll, named]
        exact fun group => absurd group (by simpa using dstLow))
    (by simp; omega) (by rw [word_drop, length, List.length_drop])
    (by rw [word_drop, words, List.length_drop]; exact sum)
  rw [← reads, bytes]
  refine ⟨own, fun _ _ => ⟨fields.classified own, fun six => by rw [ends] at six; cases six⟩, _, d, at_, accepted,
    port.trans (word_drop _ _ _), ?_⟩
  have limited := (Bool.or_eq_false_iff.mp srcGroup).2
  have multicast := (Bool.or_eq_false_iff.mp srcGroup).1
  rintro (group | wide' | cast | away)
  · exact Bool.false_ne_true (dstGroup.symm.trans group)
  · exact Bool.false_ne_true (wide.symm.trans wide')
  · simp [Udp.Host.Arrival.linkBroadcast, link] at cast
  · simp [Udp.Host.NotSingleHost, Udp.Host.Arrival.ctxAt, Udp.Host.srcOf, srcZero, srcLoop, srcE, limited, multicast,
      Udp.Host.Arrival.sourceFacts, directed] at away
    exact srcFirst away

end StackAccept
