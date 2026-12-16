import StackProofs.Top.Glue.PollAnyIpV4Arrival
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4View

/-! # An IPv4 datagram handed up at an address the host only takes in

The record handed up reads nothing of the host's address table when the destination is the host's
own, so for an address taken in it is the one a host gives that holds this address alone. That
record is the one of the wider host, which names the address among the interface's. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV4 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32}
  {g6 : List U128} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {s : StackDriven.IpState R MB} {q : Whole.State}

/-- What is known of an address taken in for a datagram: it is the datagram's destination, a
unicast address, not held, and no broadcast address of the host. -/
theorem takenFor4_unicast {host : StackDifftest.StackHost R MB} {p : List UInt8} {d : U32}
    (named : (takenFor4 host p).v4 = some d) :
    d = wireDestination4 p ∧ unicastSource4 d = true ∧
      bcastHop4 (ipAdmissionView host).addresses4 d = false := by
  obtain ⟨is, takes, _, _⟩ := takenFor4_named.2.2 d named
  refine ⟨is, ?_, ?_⟩
  · unfold IpAdmissionView.takes4 at takes
    simp only [Bool.and_eq_true] at takes
    exact takes.1.2
  · unfold takenFor4 IpAdmissionView.arrivesFor4 at named
    split at named
    · rename_i open_
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at open_
      rw [is]; exact open_.1
    · cases named

/-- The datagram handed up for an address taken in, read at the wider host. -/
theorem native_datagram_taken (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) {p : Slice U8}
    {header : fictionet_proto_ip.ipv4.Header} (info : TakenPost p header)
    {link : fictionet_interface_packets.LinkCast} {d : U32}
    (named : (takenFor4 s.host (wire p.val)).v4 = some d)
    (addressed : Addressed4 (hostTaking4 c e4 e6 g4 g6 s.host (wire p.val)) (wire p.val) (castOf link))
    (unicast : link ≠ .Broadcast) (whole : Whole4 (wire p.val)) (transport : v4Protocol (wire p.val) ≠ 1)
    {packet : Slice U8} (packetWire : wire packet.val = datagram4 (wire p.val)) :
    ∃ dg specific interfaces, v4.datagram (ipMem R MB) s.host header .Ours link packet = ok dg ∧
      dg.packet = packet ∧
      SpecDest (hostTaking4 c e4 e6 g4 g6 s.host (wire p.val)) false (destination4 (wire p.val)) specific ∧
      InterfaceAddresses (hostTaking4 c e4 e6 g4 g6 s.host (wire p.val)) false interfaces ∧
      ReadDatagram4 dg (received4 (hostTaking4 c e4 e6 g4 g6 s.host (wire p.val)) (wire p.val) (castOf link)
        specific interfaces) := by
  set cfg := hostTaking4 c e4 e6 g4 g6 s.host (wire p.val) with cfgIs
  obtain ⟨is, unicastD, narrow⟩ := takenFor4_unicast named
  obtain ⟨_, _, held, _⟩ := inv.reading
  rw [held] at narrow
  have to_ : header.destination = d := by rw [is]; exact (word4_of info.destination_eq).symm
  simp only [unicastSource4, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at unicastD
  obtain ⟨⟨notZero, notLoop⟩, low⟩ := unicastD
  have no32 : ¬ (32#u8 : U8).val < 31 := by decide
  -- a host that holds this address alone
  let one : List Cidr4 := [⟨d, 32#u8⟩]
  let c1 : Config := { c with mtu := 1280#usize, any_ip := false, loopback := true }
  let host1 : StackDifftest.StackHost R MB :=
    { s.host with v4 := Array.make 4#usize [⟨d, 32#u8⟩, ⟨d, 32#u8⟩, ⟨d, 32#u8⟩, ⟨d, 32#u8⟩], v4_len := 1#usize }
  have base := inv.cfgOk.asConfigOk
  have valid : ConfigOk c1 one e6 g4 g6 := {
    mtu_ge := base.mtu_ge, mtu_le := base.mtu_le, hop_limit_pos := base.hop_limit_pos
    reassembly_timeout_pos := base.reassembly_timeout_pos, any_ip_off := rfl
    addrs6_ok := base.addrs6_ok, groups4_ok := base.groups4_ok, groups6_ok := base.groups6_ok
    addrs4_ok := by
      intro cidr inside
      obtain rfl := List.mem_singleton.mp inside
      exact {
        prefix_le := by show (32#u8 : U8).val ≤ 32; decide
        net_ne_zero := by simpa using notZero
        net_ne_loopback := by simpa using notLoop
        net_below_multicast := by show d.val / 16777216 < 224; omega
        directed_ne_max := fun short => (no32 short).elim
        not_directed := fun other there short => by
          obtain rfl := List.mem_singleton.mp there; exact (no32 short).elim } }
  have localOne : IsLocal4 one header.destination := ⟨⟨d, 32#u8⟩, List.mem_singleton.mpr rfl, by rw [to_]⟩
  have noNet (x : U32) : ¬ ∃ cidr ∈ one, cidr.«prefix».val < 31 ∧ (directed cidr).toNat = x.val := by
    rintro ⟨cidr, inside, short, _⟩
    obtain rfl := List.mem_singleton.mp inside
    exact no32 short
  have notBroadcastOne : ¬ IsBcast4 one header.destination := by
    rw [to_]
    rintro (top | zero | net)
    · omega
    · exact notZero (by rw [zero]; rfl)
    · exact noNet d net
  have long : 20 ≤ (wire p.val).length := info.well_formed.1
  have sourceIs : source4 (wire p.val) = natBytes 4 header.source.val :=
    slice4_word (by omega) info.source_eq
  have destinationIs : destination4 (wire p.val) = natBytes 4 d.val :=
    slice4_word (by omega) (by rw [← to_]; exact info.destination_eq)
  obtain ⟨_, sourceOk, _⟩ := addressed
  have sourceValid : validSource4 (hostOf c e4 e6 g4 g6) (natBytes 4 header.source.val) = true := by
    unfold validSource4InProfile at sourceOk
    simp only [Bool.and_eq_true] at sourceOk
    rw [← sourceIs]; exact sourceOk.1
  have sourceFacts := (validSource4_hostOf_iff c e4 e6 g4 g6 header.source).mp sourceValid
  have sourceOne : validSource4 (hostOf c1 one e6 g4 g6) (natBytes 4 header.source.val) = true :=
    (validSource4_hostOf_iff c1 one e6 g4 g6 header.source).mpr fun bad => by
      rcases bad with high | loop | net
      · exact sourceFacts (.inl high)
      · exact sourceFacts (.inr (.inl loop))
      · exact noNet _ net
  have addressedOne : Addressed4 (hostOf c1 one e6 g4 g6) (wire p.val) (castOf link) := by
    refine ⟨?_, ?_, fun wide => absurd wide (by cases link <;> simp [castOf] at unicast ⊢)⟩
    · rw [destinationIs, ← to_, destined4_hostOf_iff c1 one e6 g4 g6 valid]
      exact ⟨by rw [to_]; exact notLoop, .inl localOne⟩
    · rw [sourceIs]
      show (validSource4 _ _ && !(false && _)) = true
      rw [sourceOne]; rfl
  obtain ⟨dg, delivery⟩ := datagram_spec (ipMem R MB) c1 one e6 g4 g6 valid host1 host1.v4.to_slice rfl
    (by show (1#usize : Usize).val ≤ _; simp [host1]) (by simp [host1, one, Array.make]) header .Ours link packet (wire p.val)
    info.well_formed whole transport packetWire info.header_len_eq info.total_len_eq info.source_eq
    info.destination_eq info.tos_eq (by nofun) (by nofun) addressedOne
    ⟨fun _ => ⟨addressedOne, localOne, unicast⟩, fun _ => rfl⟩
    ⟨fun no => (by cases no), fun no => absurd no.2.1 notBroadcastOne⟩
  obtain ⟨specific, interfaces, specificOne, _, read⟩ := delivery.received
  have quiet (a : U32) (no : ¬ ∃ cidr ∈ e4, cidr.«prefix».val < 31 ∧ (directed cidr).toNat = a.val) :
      (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 a.val) = false :=
    Bool.eq_false_iff.mpr fun yes => no ((broadcast4_hostOf_iff c e4 e6 g4 g6 a).mp yes)
  have quietOne (a : U32) : (hostOf c1 one e6 g4 g6).broadcast4 (natBytes 4 a.val) = false :=
    Bool.eq_false_iff.mpr fun yes => noNet a ((broadcast4_hostOf_iff c1 one e6 g4 g6 a).mp yes)
  have noNetD : ¬ ∃ cidr ∈ e4, cidr.«prefix».val < 31 ∧ (directed cidr).toNat = d.val := by
    rintro ⟨cidr, inside, short, same⟩
    unfold bcastHop4 at narrow
    rw [Bool.or_eq_false_iff, List.any_eq_false] at narrow
    exact narrow.2 cidr inside (decide_eq_true ⟨short, same⟩)
  have destinationQuiet : cfg.broadcast4 (destination4 (wire p.val)) =
      (hostOf c1 one e6 g4 g6).broadcast4 (destination4 (wire p.val)) := by
    rw [destinationIs, quietOne]; exact quiet d noNetD
  have sourceQuiet : cfg.broadcast4 (source4 (wire p.val)) =
      (hostOf c1 one e6 g4 g6).broadcast4 (source4 (wire p.val)) := by
    rw [sourceIs, quietOne]; exact quiet _ fun net => sourceFacts (.inr (.inr net))
  have reply : mayReport4 cfg (wire p.val) (castOf link) =
      mayReport4 (hostOf c1 one e6 g4 g6) (wire p.val) (castOf link) := by
    unfold mayReport4 singleHost4 broadcastTo4
    rw [destinationQuiet, sourceQuiet]
  refine ⟨dg, specific, natBytes 4 d.val :: e4.map (fun cidr => natBytes 4 cidr.address.val), ?_,
    delivery.packet_eq, ?_, fun a => ?_, ?_⟩
  · rw [← delivery.run]
    have same : v4.specific (ipMem R MB) s.host true = v4.specific (ipMem R MB) host1 true := by
      unfold v4.specific; rfl
    unfold v4.datagram
    simp only [bind_ok, same]
  · unfold SpecDest broadcastTo4 at specificOne ⊢
    rw [destinationQuiet]
    have none_ : (limited4 (destination4 (wire p.val)) || zero4 (destination4 (wire p.val)) ||
        (hostOf c1 one e6 g4 g6).broadcast4 (destination4 (wire p.val)) ||
        multicast4 (destination4 (wire p.val))) = false := by
      have far := mt (broadcastTo4_hostOf_iff c1 one e6 g4 g6 header.destination).mp notBroadcastOne
      rw [to_] at far
      rw [destinationIs, Bool.or_eq_false_iff]
      refine ⟨Bool.eq_false_iff.mpr far, Bool.eq_false_iff.mpr fun group => ?_⟩
      have := (multicast4_natBytes d).mp group
      omega
    simp only [Bool.false_eq_true, ↓reduceIte, none_] at specificOne ⊢
    exact specificOne
  · show a ∈ _ ↔ ((hostOf c e4 e6 g4 g6).local4 a || (takenFor4 s.host (wire p.val)).names4 a) = true
    rw [hostOf_local4, TakenAddress.names4, named, Bool.or_eq_true, List.any_eq_true, List.mem_cons, List.mem_map,
      or_comm]
    simp only [Option.any_some, beq_iff_eq]
    refine or_congr ⟨?_, ?_⟩ Iff.rfl
    · rintro ⟨cidr, inside, rfl⟩; exact ⟨cidr, inside, rfl⟩
    · rintro ⟨cidr, inside, rfl⟩; exact ⟨cidr, inside, rfl⟩
  · have same : received4 cfg (wire p.val) (castOf link) specific
          (natBytes 4 d.val :: e4.map (fun cidr => natBytes 4 cidr.address.val)) =
        { received4 (hostOf c1 one e6 g4 g6) (wire p.val) (castOf link) specific interfaces with
          interfaceAddresses := natBytes 4 d.val :: e4.map (fun cidr => natBytes 4 cidr.address.val) } := by
      unfold received4
      rw [reply, destinationQuiet, sourceQuiet]
    rw [same]
    exact read

#print axioms takenFor4_unicast
#print axioms native_datagram_taken

end StackGlue.Poll
