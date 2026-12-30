import IpLayer.Lemmas.Host.SendsFrom4
import IpLayer.Lemmas.Host.SendsFrom6
import IpLayer.Lemmas.Host.StaticRouteSelection
import IpLayer.Lemmas.Host.KeptHop4
import IpLayer.Lemmas.Host.NextHop6Family
import IpLayer.Lemmas.Queue.FragmentOctets
import IpLayer.Lemmas.Queue.PhysicalMessage
import IpLayer.Lemmas.Queue.Rehop
import IpLayer.Lemmas.V4.Base.Taken
import Ipv6Walk.Octets
import Ipv6Write
import Library
import FictionetLayerIp.Groups.Host_holds4_loop

/-! Read the exact native route decision for the packet occupying an ICMP slot. -/

open Aeneas Aeneas.Std Result
open fictionet_core.addresses (Address)
open fictionet_layer_ip IpLayerWire IpLayerQueue
open FictionetSpec.Ip

set_option autoImplicit false

namespace IpLayerDropTo

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

local notation "HostState" => Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Mem" => memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6

/-- Native IPv4 routing uses the whole saved key, including source and TOS. The rest of a datagram that has `begun` to leave keeps
its `old` hop while the host allows it (`Host.kept_hop4`). -/
def nativeOwedPacketHop4 (mem : Mem) (host : HostState) (packet : Slice U8) (begun : Bool) (old : Address) (now : U64) :
    Result (Option Address) := do
  let decoded ← v4.taken packet
  match decoded with
  | none => ok none
  | some header =>
    let admitted ←
      if header.source = 0#u32 ∧ header.protocol = igmp.PROTOCOL then ok true
      else Host.sends_from4 mem host header.source
    if admitted then
      if begun then Host.kept_hop4 mem host old header.destination
      else
        let routed ← Host.next_hop4_for_at mem host header.source header.destination header.tos now
        match routed with
        | none => ok none
        | some hop =>
          let address ← Address.v4 hop
          ok (some address)
    else ok none

/-- Native IPv6 routing checks the saved source or the literal unspecified MLD guard. The rest of a datagram that has `begun` to
leave keeps its `old` hop. -/
def nativeOwedPacketHop6 (mem : Mem) (host : HostState) (packet : Slice U8) (begun : Bool) (old : Address) (now : U64) :
    Result (Option Address) := do
  let decoded ← fictionet_proto_ip.ipv6.fixed packet
  match decoded with
  | none => ok none
  | some header =>
    let admitted ←
      if header.source = 0#u128 ∧ header.destination = mld.ALL_MLDV2_ROUTERS then ok true
      else Host.sends_from6 mem host header.source
    if admitted then
      if begun then ok (some old) else Host.next_hop6_at mem host header.destination now
    else ok none

theorem nativeOwedPacketHop4_read (mem : Mem) (host : HostState)
    (slot : Usize) (packet : Slice U8) (message : icmp.Message) (now : U64)
    (read : icmp.Icmp.message_bytes mem host.icmp slot = ok packet) :
    Host.owed_hop4 mem host slot message now =
      nativeOwedPacketHop4 mem host packet (message.gone != 0#usize) message.hop now := by
  unfold Host.owed_hop4 nativeOwedPacketHop4
  simp only [read, bind_ok]
  refine congrArg _ (funext fun decoded => ?_)
  rcases decoded with _ | header
  · rfl
  by_cases source : header.source = 0#u32 <;> by_cases protocol : header.protocol = igmp.PROTOCOL <;>
    simp only [source, protocol, and_self, and_true, and_false, ↓reduceIte, bind_ok, decide_true, decide_false,
      Bool.false_eq_true] <;> rfl

theorem nativeOwedPacketHop6_read (mem : Mem) (host : HostState)
    (slot : Usize) (packet : Slice U8) (message : icmp.Message) (now : U64)
    (read : icmp.Icmp.message_bytes mem host.icmp slot = ok packet) :
    Host.owed_hop6 mem host slot message now =
      nativeOwedPacketHop6 mem host packet (message.gone != 0#usize) message.hop now := by
  unfold Host.owed_hop6 nativeOwedPacketHop6
  simp only [read, bind_ok]
  refine congrArg _ (funext fun decoded => ?_)
  rcases decoded with _ | header
  · rfl
  by_cases source : header.source = 0#u128 <;> by_cases destination : header.destination = mld.ALL_MLDV2_ROUTERS <;>
    simp only [source, destination, and_self, and_true, and_false, ↓reduceIte, bind_ok, decide_true, decide_false,
      Bool.false_eq_true]

/-- The route computation can use the initial host throughout compaction:
only the input octets need to be read from the current ring. -/
theorem nativeOwedPacketHop4_ring (mem : Mem) (host : HostState)
    (ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (packet : Slice U8) (begun : Bool) (old : Address) (now : U64) :
    nativeOwedPacketHop4 mem { host with icmp := ring } packet begun old now =
      nativeOwedPacketHop4 mem host packet begun old now := by
  have same := IpLayerHost.SameRouting.queue host ring
  unfold nativeOwedPacketHop4
  simp only [IpLayerHost.sends_from4_reads mem same, IpLayerHost.kept_hop4_reads mem same, IpLayerHost.next_hop4_for_at_reads mem
      same]

/-- The IPv6 route of a packet reads only what the choice of a route reads. -/
theorem nativeOwedPacketHop6_reads (mem : Mem) {a b : HostState} (same : IpLayerHost.SameRouting a b)
    (packet : Slice U8) (begun : Bool) (old : Address) (now : U64) :
    nativeOwedPacketHop6 mem a packet begun old now = nativeOwedPacketHop6 mem b packet begun old now := by
  unfold nativeOwedPacketHop6
  simp only [IpLayerHost.sends_from6_reads mem same, IpLayerHost.next_hop6_at_reads mem same]

theorem nativeOwedPacketHop6_ring (mem : Mem) (host : HostState)
    (ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (packet : Slice U8) (begun : Bool) (old : Address) (now : U64) :
    nativeOwedPacketHop6 mem { host with icmp := ring } packet begun old now =
      nativeOwedPacketHop6 mem host packet begun old now :=
  nativeOwedPacketHop6_reads mem (IpLayerHost.SameRouting.queue host ring) packet begun old now

/-- A family pass reads the same saved packet bytes as the physical FIFO witness.
The other family keeps its original hop without decoding or routing. -/
theorem native_revalidated_owed_slot_read (mem : Mem) (host : HostState)
    (family : reasm.Version) (now : U64) (ms : Slice icmp.Message) (bs : Slice U8)
    (hms : mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref host.icmp.queue = ok ms)
    (hbs : mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref host.icmp.bytes = ok bs)
    (messageRoom : host.icmp.count.val ≤ ms.length)
    (byteRoom : host.icmp.count.val * host.icmp.size.val ≤ bs.length)
    (arenaBound : host.icmp.count.val * host.icmp.size.val ≤ Usize.max)
    (slot : Usize) (active : slot.val < host.icmp.count.val) (message : icmp.Message)
    (metadata : ms.val[slot.val]? = some message) (fits : message.len.val ≤ host.icmp.size.val) :
    ∃ packet, wire packet.val = (frameAt message bs host.icmp.size.val slot.val).bytes ∧
      Host.revalidated_owed_hop mem host family slot message now =
        match family, message.hop with
        | .V4, .V4 _ => nativeOwedPacketHop4 mem host packet (message.gone != 0#usize) message.hop now
        | .V6, .V6 _ => nativeOwedPacketHop6 mem host packet (message.gone != 0#usize) message.hop now
        | _, old => ok (some old) := by
  obtain ⟨packet, read, exactBytes⟩ :=
    message_bytes_spec mem host.icmp ms bs hms hbs messageRoom byteRoom arenaBound
      slot active message metadata fits
  refine ⟨packet, exactBytes, ?_⟩
  unfold Host.revalidated_owed_hop
  cases family <;> cases hop : message.hop <;> dsimp only <;> first
    | exact hop ▸ nativeOwedPacketHop4_read mem host slot packet message now read
    | exact hop ▸ nativeOwedPacketHop6_read mem host slot packet message now read

private def nativeOctets (wireBytes : List UInt8) : List U8 :=
  wireBytes.map fun octet => ⟨octet.toBitVec⟩

private theorem nativeOctets_wire (octets : List U8) : nativeOctets (wire octets) = octets := by
  induction octets with
  | nil => rfl
  | cons head tail ih =>
    cases head
    simp only [nativeOctets, wire, List.map_cons]
    exact congrArg (List.cons _) ih

private def nativeWireSlice (wireBytes : List UInt8) : Option (Slice U8) :=
  if fits : (nativeOctets wireBytes).length ≤ Usize.max then
    some (Slice.from (nativeOctets wireBytes) fits)
  else none

private theorem nativeWireSlice_wire (packet : Slice U8) :
    nativeWireSlice (wire packet.val) = some packet := by
  simp [nativeWireSlice, nativeOctets_wire]

private theorem nativeWireSlice_of (bytes : List UInt8) (fits : bytes.length ≤ Usize.max) :
    ∃ packet, nativeWireSlice bytes = some packet ∧ wire packet.val = bytes := by
  have long : (nativeOctets bytes).length ≤ Usize.max := by simpa [nativeOctets] using fits
  refine ⟨Slice.from _ long, by rw [nativeWireSlice, dite_eq_left long], ?_⟩
  simp [Slice.from_val, nativeOctets, wire, Function.comp_def]

private def nativeWireAddress (wireBytes : List UInt8) : Option Address :=
  let bytes := nativeOctets wireBytes
  if v4 : bytes.length = (4#usize : Usize).val then some (.V4 (Array.from bytes v4))
  else if v6 : bytes.length = (16#usize : Usize).val then some (.V6 (Array.from bytes v6))
  else none

private theorem nativeWireAddress_addrOf (hop : Address) :
    nativeWireAddress (addrOf hop) = some hop := by
  cases hop with
  | V4 octets => simp [nativeWireAddress, addrOf, nativeOctets_wire]
  | V6 octets =>
    simp [nativeWireAddress, addrOf, nativeOctets_wire]

/-- The exact native decision as a function of a previously recorded physical
FIFO frame. The outer option says whether its encoded slot can be reconstructed. -/
def nativeOwedFrameDecision (mem : Mem) (host : HostState)
    (family : reasm.Version) (begun : Bool) (now : U64) (frame : StackBoundary.Frame) :
    Option (Result (Option Address)) := do
  let old ← nativeWireAddress frame.nextHop
  let packet ← nativeWireSlice frame.bytes
  match family, old with
  | .V4, .V4 _ => some (nativeOwedPacketHop4 mem host packet begun old now)
  | .V6, .V6 _ => some (nativeOwedPacketHop6 mem host packet begun old now)
  | _, old => some (ok (some old))

/-- What the recheck decides of a hop and a packet. -/
theorem nativeOwedFrameDecision_frame (mem : Mem) (host : HostState) (family : reasm.Version) (begun : Bool) (now : U64)
    (hop : Address) (packet : Slice U8) :
    nativeOwedFrameDecision mem host family begun now ⟨addrOf hop, wire packet.val, 0⟩ = some (match family, hop with
      | .V4, .V4 _ => nativeOwedPacketHop4 mem host packet begun hop now
      | .V6, .V6 _ => nativeOwedPacketHop6 mem host packet begun hop now
      | _, old => ok (some old)) := by
  simp only [nativeOwedFrameDecision, nativeWireAddress_addrOf, nativeWireSlice_wire, Option.bind_eq_bind,
      Option.bind_some]
  cases family <;> cases hop <;> rfl

/-- The IPv6 recheck's decision on a frame reads only what the choice of a route reads. -/
theorem nativeOwedFrameDecision6_reads (mem : Mem) {a b : HostState} (same : IpLayerHost.SameRouting a b)
    (begun : Bool) (now : U64) (frame : StackBoundary.Frame) :
    nativeOwedFrameDecision mem a .V6 begun now frame = nativeOwedFrameDecision mem b .V6 begun now frame := by
  have reads (host : HostState) : nativeOwedFrameDecision mem host .V6 begun now frame = (do
      let old ← nativeWireAddress frame.nextHop
      let packet ← nativeWireSlice frame.bytes
      match old with
      | .V4 _ => some (ok (some old))
      | .V6 _ => some (nativeOwedPacketHop6 mem host packet begun old now)) := by
    unfold nativeOwedFrameDecision
    refine congrArg _ (funext fun old => congrArg _ (funext fun packet => ?_))
    cases old <;> rfl
  rw [reads a, reads b]
  simp only [nativeOwedPacketHop6_reads mem same]

/-- An owed frame is a hop and the octets of a packet that fits a slice. -/
theorem owed_frame_form {mem : Mem} {ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {frames : List StackBoundary.Frame} (owed : Owes mem ring frames)
    {frame : StackBoundary.Frame} (member : frame ∈ frames) :
    ∃ (hop : Address) (packet : Slice U8), frame = ⟨addrOf hop, wire packet.val, 0⟩ := by
  obtain ⟨held, holds, rfl⟩ := owed
  obtain ⟨m, inside, there⟩ := List.mem_flatMap.mp member
  obtain ⟨now, sound, same, -, rfl⟩ := (holds.sound m inside).frame frame there
  obtain ⟨at_, bound, rfl⟩ := List.getElem_of_mem inside
  obtain ⟨ms, bs, arenas⟩ := holds.slices
  obtain ⟨r, -, -, stored⟩ := arenas.slots at_ bound
  rw [stored] at same
  have short : now.bytes.length ≤ Usize.max := by
    rw [congrArg StackBoundary.Frame.bytes same]
    have := bs.property
    simp only [messageAt, frameAt, wire_length, List.length_take, List.length_drop]
    omega
  obtain ⟨packet, -, octets⟩ := nativeWireSlice_of now.first.bytes (by
    have := sound.first_length
    scalar_tac)
  refine ⟨r.hop, packet, ?_⟩
  rw [octets, show addrOf r.hop = now.first.nextHop by rw [now.first_nextHop]; exact (congrArg StackBoundary.Frame.nextHop same).symm]
  have tos : now.first.tos = 0 := by
    unfold OwedMessage.first
    split
    · exact congrArg StackBoundary.Frame.tos same
    · rfl
  rw [← tos]

/-- What the native recheck decides of a frame: the route its octets give, when the pass is of
the hop's family, and the hop it has otherwise. -/
theorem nativeOwedFrameDecision_form (mem : Mem) (host : HostState) (family : reasm.Version) (begun : Bool)
    (now : U64) (hop : Address) (packet : Slice U8) (tos : Nat) :
    nativeOwedFrameDecision mem host family begun now ⟨addrOf hop, wire packet.val, tos⟩ =
      some (match family, hop with
        | .V4, .V4 _ => nativeOwedPacketHop4 mem host packet begun hop now
        | .V6, .V6 _ => nativeOwedPacketHop6 mem host packet begun hop now
        | _, old => ok (some old)) := by
  unfold nativeOwedFrameDecision
  dsimp only
  rw [nativeWireAddress_addrOf, nativeWireSlice_wire]
  cases family <;> cases hop <;> rfl

/-- What the recheck reads in the header of a datagram decides its hop. -/
private theorem nativeOwedPacketHop4_same (mem : Mem) (host : HostState) (begun : Bool) (old : Address) (now : U64) {a b : Slice U8}
    (formedA : Host.WellFormed4 (wire a.val) ∧ Host.Clean4 (wire a.val))
    (formedB : Host.WellFormed4 (wire b.val) ∧ Host.Clean4 (wire b.val))
    (tos : v4Tos (wire a.val) = v4Tos (wire b.val)) (protocol : v4Protocol (wire a.val) = v4Protocol (wire b.val))
    (source : v4Src (wire a.val) = v4Src (wire b.val)) (destination : v4Dst (wire a.val) = v4Dst (wire b.val)) :
    nativeOwedPacketHop4 mem host a begun old now = nativeOwedPacketHop4 mem host b begun old now := by
  obtain ⟨readA, runA, headerA⟩ := ok_of_spec (IpLayerV4.taken_spec a)
  obtain ⟨readB, runB, headerB⟩ := ok_of_spec (IpLayerV4.taken_spec b)
  cases readA with
  | none => exact absurd formedA headerA
  | some x =>
    cases readB with
    | none => exact absurd formedB headerB
    | some y =>
      have tos : x.tos = y.tos := UScalar.eq_of_val_eq (by rw [headerA.tos_eq, headerB.tos_eq, tos])
      have protocol : x.protocol = y.protocol :=
          UScalar.eq_of_val_eq (by rw [headerA.protocol_eq, headerB.protocol_eq, protocol])
      have source : x.source = y.source := UScalar.eq_of_val_eq (by rw [headerA.source_eq, headerB.source_eq, source])
      have destination : x.destination = y.destination :=
        UScalar.eq_of_val_eq (by rw [headerA.destination_eq, headerB.destination_eq, destination])
      simp only [nativeOwedPacketHop4, runA, runB, bind_ok, tos, protocol, source, destination]

private theorem nativeOwedPacketHop6_same (mem : Mem) (host : HostState) (begun : Bool) (old : Address) (now : U64) {a b : Slice U8}
    (longA : 40 ≤ (wire a.val).length) (longB : 40 ≤ (wire b.val).length) (versionA : v6Version (wire a.val) = 6)
    (versionB : v6Version (wire b.val) = 6) (source : v6Src (wire a.val) = v6Src (wire b.val))
    (destination : v6Dst (wire a.val) = v6Dst (wire b.val)) :
    nativeOwedPacketHop6 mem host a begun old now = nativeOwedPacketHop6 mem host b begun old now := by
  obtain ⟨readA, runA, headerA⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C a)
  obtain ⟨readB, runB, headerB⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C b)
  rw [← wire_eq] at headerA headerB
  cases readA with
  | none => exact headerA.elim (fun short => absurd short.1 (by omega)) fun bad => absurd versionA bad.2.2
  | some x =>
    cases readB with
    | none => exact headerB.elim (fun short => absurd short.1 (by omega)) fun bad => absurd versionB bad.2.2
    | some y =>
      obtain ⟨-, -, -, -, -, sourceA, destinationA⟩ := headerA
      obtain ⟨-, -, -, -, -, sourceB, destinationB⟩ := headerB
      have source : x.source = y.source := UScalar.eq_of_val_eq (by rw [sourceA, sourceB, source])
      have destination : x.destination = y.destination :=
          UScalar.eq_of_val_eq (by rw [destinationA, destinationB, destination])
      simp only [nativeOwedPacketHop6, runA, runB, bind_ok, source, destination]

private theorem nativeWireAddress_length {bytes : List UInt8} {hop : Address}
    (read : nativeWireAddress bytes = some hop) :
    bytes.length = (addrOf hop).length := by
  unfold nativeWireAddress at read
  dsimp only at read
  split at read
  · obtain rfl := Option.some.inj read
    simp [nativeOctets, addrOf]
  · split at read
    · obtain rfl := Option.some.inj read
      simp [nativeOctets, addrOf]
    · cases read

private theorem nativeOwedFrameDecision_read (mem : Mem) (host : HostState) (family : reasm.Version) (begun : Bool) (now : U64)
    {frame : StackBoundary.Frame} {packet : Slice U8} (octets : nativeWireSlice frame.bytes = some packet) :
    nativeOwedFrameDecision mem host family begun now frame = (nativeWireAddress frame.nextHop).bind fun old =>
      match family, old with
      | .V4, .V4 _ => some (nativeOwedPacketHop4 mem host packet begun old now)
      | .V6, .V6 _ => some (nativeOwedPacketHop6 mem host packet begun old now)
      | _, old => some (ok (some old)) := by
  simp only [nativeOwedFrameDecision, octets, Option.bind_eq_bind, Option.bind_some]

/-- The recheck decides a message and its next fragment alike. -/
theorem nativeOwedFrameDecision_fragment (mem : Mem) (host : HostState) (family : reasm.Version) (begun : Bool) (now : U64)
    {m : OwedMessage} (cut : m.Fragmented) :
    nativeOwedFrameDecision mem host family begun now m.fragment = nativeOwedFrameDecision mem host family begun now m.toFrame := by
  have waiting := cut.waiting
  have most := cut.most.trans m.longest_le
  have wide : 65583 ≤ Usize.max := by scalar_tac
  have short : m.fragment.bytes.length ≤ Usize.max := by
    have := cut.fragment_length
    simp only [OwedMessage.header, OwedMessage.left] at waiting this
    split at waiting <;> split at this <;> omega
  obtain ⟨part, readPart, octetsPart⟩ := nativeWireSlice_of _ short
  obtain ⟨whole, readWhole, octetsWhole⟩ := nativeWireSlice_of m.bytes (by omega)
  rw [nativeOwedFrameDecision_read mem host family begun now readPart,
      nativeOwedFrameDecision_read mem host family begun now readWhole]
  refine Option.bind_congr fun old address => ?_
  have long : m.nextHop.length = (addrOf old).length := nativeWireAddress_length address
  rcases cut.datagram with ⟨four, formed, clean, -⟩ | ⟨sixteen, version, -⟩
  · cases old with
    | V6 _ => simp [four, addrOf] at long
    | V4 _ =>
      cases family with
      | V6 => rfl
      | V4 =>
        have most := cut.most4 four
        simp only [OwedMessage.header, OwedMessage.fragment, OwedMessage.left, four, ↓reduceIte] at waiting octetsPart
        generalize size : min (m.bytes.length - 20 - m.gone) m.piece = data at octetsPart
        have fields := OwedMessage.fragment4_fields m.bytes m.gone data (by omega)
        have cutFormed := OwedMessage.fragment4_formed m.bytes m.gone data (by omega) (by omega)
        rw [← octetsPart] at cutFormed
        rw [← octetsPart, ← octetsWhole] at fields
        rw [← octetsWhole] at formed clean
        exact congrArg some (nativeOwedPacketHop4_same mem host _ _ now cutFormed ⟨formed, clean⟩ fields.tos fields.protocol
          fields.source fields.destination)
  · cases old with
    | V4 _ => simp [sixteen, addrOf] at long
    | V6 _ =>
      cases family with
      | V4 => rfl
      | V6 =>
        simp only [OwedMessage.header, OwedMessage.fragment, sixteen, Nat.reduceEqDiff,
            ↓reduceIte] at waiting octetsPart
        have fields := OwedMessage.fragment6_fields m.bytes m.identification m.gone (min m.left m.piece)
        have room : 40 ≤ m.bytes.length := by omega
        rw [← octetsPart, ← octetsWhole] at fields
        rw [← octetsWhole] at version room
        exact congrArg some (nativeOwedPacketHop6_same mem host _ _ now fields.long room fields.version version fields.source
          fields.destination)

private def returnedHop (answer : Result (Option Address)) : Option Address :=
  match answer.match with
  | .ok hop => hop
  | _ => none

private theorem returnedHop_ok (hop : Option Address) : returnedHop (ok hop) = hop := by
  simp [returnedHop]

private theorem returnedHop_some {answer : Result (Option Address)} {hop : Address}
    (returned : returnedHop answer = some hop) :
    answer = ok (some hop) := by
  cases answer with
  | ret chosen => exact congrArg ok ((returnedHop_ok chosen).symm.trans returned)
  | vis _ _ => simp [returnedHop] at returned
  | div => simp [returnedHop] at returned

/-- The hop projected from a successful packet decision. The compaction proof
establishes that each visited frame has a successfully decoded native result. -/
def nativeObservedHop (mem : Mem) (host : HostState) (family : reasm.Version) (begun : Bool)
    (now : U64) (frame : StackBoundary.Frame) : Option Address :=
  match nativeOwedFrameDecision mem host family begun now frame with
  | some answer => returnedHop answer
  | none => none

/-- The hop the IPv6 recheck gives a frame reads only what the choice of a route reads. -/
theorem nativeObservedHop6_reads (mem : Mem) {a b : HostState} (same : IpLayerHost.SameRouting a b)
    (begun : Bool) (now : U64) : nativeObservedHop mem a .V6 begun now = nativeObservedHop mem b .V6 begun now := by
  funext frame
  rw [nativeObservedHop, nativeOwedFrameDecision6_reads mem same, nativeObservedHop]

/-- A decision that is made is the hop observed. -/
theorem nativeObservedHop_eq {mem : Mem} {host : HostState} {family : reasm.Version} {begun : Bool} {now : U64}
    {frame : StackBoundary.Frame} {hop : Option Address}
    (decided : nativeOwedFrameDecision mem host family begun now frame = some (ok hop)) :
    nativeObservedHop mem host family begun now frame = hop := by
  unfold nativeObservedHop
  rw [decided]
  rfl

/-- The hop the recheck gives is of the family of the one before. -/
theorem nativeObservedHop_family {mem : Mem} {host : HostState} {family : reasm.Version} {begun : Bool} {now : U64}
    {frame : StackBoundary.Frame} {hop : Address} (chosen : nativeObservedHop mem host family begun now frame = some hop) :
    (addrOf hop).length = frame.nextHop.length := by
  unfold nativeObservedHop nativeOwedFrameDecision at chosen
  cases address : nativeWireAddress frame.nextHop with
  | none => simp [address] at chosen
  | some old =>
    rw [nativeWireAddress_length address]
    cases octets : nativeWireSlice frame.bytes with
    | none => simp [address, octets] at chosen
    | some packet =>
      simp only [address, octets, Option.bind_eq_bind, Option.bind_some] at chosen
      cases family <;> cases old <;> simp only at chosen
      · have ran := returnedHop_some chosen
        unfold nativeOwedPacketHop4 at ran
        obtain ⟨read, -, ran⟩ := Library.bind_ok_inv ran
        cases read with
        | none => cases Library.ok_inj ran
        | some header =>
          obtain ⟨admitted, -, ran⟩ := Library.bind_ok_inv ran
          split at ran
          · split at ran
            · cases IpLayerHost.kept_hop4_same ran; rfl
            · obtain ⟨routed, -, ran⟩ := Library.bind_ok_inv ran
              cases routed with
              | none => cases Library.ok_inj ran
              | some gateway =>
                simp only [(addrOf_v4 gateway).1, bind_ok] at ran
                cases Library.ok_inj ran; simp [addrOf]
          · cases Library.ok_inj ran
      · obtain rfl := Option.some.inj chosen
        rfl
      · obtain rfl := Option.some.inj chosen
        rfl
      · have ran := returnedHop_some chosen
        unfold nativeOwedPacketHop6 at ran
        obtain ⟨read, -, ran⟩ := Library.bind_ok_inv ran
        cases read with
        | none => cases Library.ok_inj ran
        | some header =>
          obtain ⟨admitted, -, ran⟩ := Library.bind_ok_inv ran
          split at ran
          · split at ran
            · cases Library.ok_inj ran; rfl
            · obtain ⟨octets, rfl⟩ := IpLayerHost.next_hop6_at_family mem host _ _ _ ran
              simp [addrOf]
          · cases Library.ok_inj ran

/-- The recheck sends a message and its fragments the same way. -/
theorem nativeObservedHop_oneWay (mem : Mem) (host : HostState) (family : reasm.Version) (begun : Bool) (now : U64) :
    OwedMessage.OneWay fun f => (nativeObservedHop mem host family begun now f).map addrOf where
  fragment m cut := by unfold nativeObservedHop; simp only [nativeOwedFrameDecision_fragment mem host family begun now cut]
  family m _ hop chosen := by
    obtain ⟨address, observed, rfl⟩ := Option.map_eq_some_iff.mp chosen
    exact nativeObservedHop_family observed

/-- Compaction may change the ring while scanning. Its decision for each actual
physical slot is still a function of the slot's prior frame and the original host. -/
theorem native_revalidated_owed_slot_decision (mem : Mem) (base host : HostState)
    (sameHost : host = { base with icmp := host.icmp })
    (family : reasm.Version) (now : U64) (ms : Slice icmp.Message) (bs : Slice U8)
    (hms : mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref host.icmp.queue = ok ms)
    (hbs : mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref host.icmp.bytes = ok bs)
    (messageRoom : host.icmp.count.val ≤ ms.length)
    (byteRoom : host.icmp.count.val * host.icmp.size.val ≤ bs.length)
    (arenaBound : host.icmp.count.val * host.icmp.size.val ≤ Usize.max)
    (slot : Usize) (active : slot.val < host.icmp.count.val) (message : icmp.Message)
    (metadata : ms.val[slot.val]? = some message) (fits : message.len.val ≤ host.icmp.size.val) :
    nativeOwedFrameDecision mem base family (message.gone != 0#usize) now (frameAt message bs host.icmp.size.val slot.val) =
      some (Host.revalidated_owed_hop mem host family slot message now) := by
  obtain ⟨packet, bytes, decision⟩ :=
    native_revalidated_owed_slot_read mem host family now ms bs hms hbs messageRoom byteRoom
      arenaBound slot active message metadata fits
  rw [decision]
  rw [show frameAt message bs host.icmp.size.val slot.val = ⟨addrOf message.hop, wire packet.val, 0⟩ by rw [bytes]; rfl,
    nativeOwedFrameDecision_frame]
  cases family <;> cases message.hop
  · exact congrArg some ((congrArg (fun h => nativeOwedPacketHop4 mem h packet _ _ now) sameHost).trans
      (nativeOwedPacketHop4_ring mem base host.icmp packet _ _ now)).symm
  · rfl
  · rfl
  · exact congrArg some ((congrArg (fun h => nativeOwedPacketHop6 mem h packet _ _ now) sameHost).trans
      (nativeOwedPacketHop6_ring mem base host.icmp packet _ _ now)).symm

end IpLayerDropTo
