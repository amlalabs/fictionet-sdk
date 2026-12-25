import IpLayer.Lemmas.Host.SendsFrom4
import IpLayer.Lemmas.Host.SendsFrom6
import IpLayer.Lemmas.Host.StaticRouteSelection
import IpLayer.Lemmas.Queue.PhysicalMessage
import FictionetLayerIp.Groups.Host_holds4_loop

/-! Read the exact native route decision for the packet occupying an ICMP slot. -/

open Aeneas Aeneas.Std Result
open fictionet_core.addresses (Address)
open fictionet_layer_ip IpLayerWire IpLayerQueue

set_option autoImplicit false

namespace IpLayerDropTo

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

local notation "HostState" => Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Mem" => memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6

/-- Native IPv4 routing uses the whole saved key, including source and TOS. -/
def nativeOwedPacketHop4 (mem : Mem) (host : HostState) (packet : Slice U8) (now : U64) :
    Result (Option Address) := do
  let decoded ← v4.taken packet
  match decoded with
  | none => ok none
  | some header =>
    let admitted ←
      if header.source = 0#u32 ∧ header.protocol = igmp.PROTOCOL then ok true
      else Host.sends_from4 mem host header.source
    if admitted then
      let routed ← Host.next_hop4_for_at mem host header.source header.destination header.tos now
      match routed with
      | none => ok none
      | some hop =>
        let address ← Address.v4 hop
        ok (some address)
    else ok none

/-- Native IPv6 routing checks the saved source or the literal unspecified MLD guard. -/
def nativeOwedPacketHop6 (mem : Mem) (host : HostState) (packet : Slice U8) (now : U64) :
    Result (Option Address) := do
  let decoded ← fictionet_proto_ip.ipv6.fixed packet
  match decoded with
  | none => ok none
  | some header =>
    let admitted ←
      if header.source = 0#u128 ∧ header.destination = mld.ALL_MLDV2_ROUTERS then ok true
      else Host.sends_from6 mem host header.source
    if admitted then Host.next_hop6_at mem host header.destination now
    else ok none

theorem nativeOwedPacketHop4_read (mem : Mem) (host : HostState)
    (slot : Usize) (packet : Slice U8) (now : U64)
    (read : icmp.Icmp.message_bytes mem host.icmp slot = ok packet) :
    Host.owed_hop4 mem host slot now = nativeOwedPacketHop4 mem host packet now := by
  unfold Host.owed_hop4 nativeOwedPacketHop4
  simp only [read, bind_ok]
  congr 1
  funext decoded
  cases decoded with
  | none => rfl
  | some header =>
    by_cases source : header.source = 0#u32 <;>
      by_cases protocol : header.protocol = igmp.PROTOCOL <;> simp [source, protocol] <;> rfl

theorem nativeOwedPacketHop6_read (mem : Mem) (host : HostState)
    (slot : Usize) (packet : Slice U8) (now : U64)
    (read : icmp.Icmp.message_bytes mem host.icmp slot = ok packet) :
    Host.owed_hop6 mem host slot now = nativeOwedPacketHop6 mem host packet now := by
  unfold Host.owed_hop6 nativeOwedPacketHop6
  simp only [read, bind_ok]
  congr 1
  funext decoded
  cases decoded with
  | none => rfl
  | some header =>
    by_cases source : header.source = 0#u128 <;>
      by_cases destination : header.destination = mld.ALL_MLDV2_ROUTERS <;> simp [source, destination]

/-- The route computation can use the initial host throughout compaction:
only the input octets need to be read from the current ring. -/
theorem nativeOwedPacketHop4_ring (mem : Mem) (host : HostState)
    (ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (packet : Slice U8) (now : U64) :
    nativeOwedPacketHop4 mem { host with icmp := ring } packet now =
      nativeOwedPacketHop4 mem host packet now := by
  have same := IpLayerHost.SameRouting.queue host ring
  unfold nativeOwedPacketHop4
  simp only [IpLayerHost.sends_from4_reads mem same, IpLayerHost.next_hop4_for_at_reads mem same]

/-- The IPv6 route of a packet reads only what the choice of a route reads. -/
theorem nativeOwedPacketHop6_reads (mem : Mem) {a b : HostState} (same : IpLayerHost.SameRouting a b)
    (packet : Slice U8) (now : U64) :
    nativeOwedPacketHop6 mem a packet now = nativeOwedPacketHop6 mem b packet now := by
  unfold nativeOwedPacketHop6
  simp only [IpLayerHost.sends_from6_reads mem same, IpLayerHost.next_hop6_at_reads mem same]

theorem nativeOwedPacketHop6_ring (mem : Mem) (host : HostState)
    (ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (packet : Slice U8) (now : U64) :
    nativeOwedPacketHop6 mem { host with icmp := ring } packet now =
      nativeOwedPacketHop6 mem host packet now :=
  nativeOwedPacketHop6_reads mem (IpLayerHost.SameRouting.queue host ring) packet now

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
      Host.revalidated_owed_hop mem host family slot message.hop now =
        match family, message.hop with
        | .V4, .V4 _ => nativeOwedPacketHop4 mem host packet now
        | .V6, .V6 _ => nativeOwedPacketHop6 mem host packet now
        | _, old => ok (some old) := by
  obtain ⟨packet, read, exactBytes⟩ :=
    message_bytes_spec mem host.icmp ms bs hms hbs messageRoom byteRoom arenaBound
      slot active message metadata fits
  refine ⟨packet, exactBytes, ?_⟩
  cases family <;> cases message.hop <;>
    simp [Host.revalidated_owed_hop]
  · exact nativeOwedPacketHop4_read mem host slot packet now read
  · exact nativeOwedPacketHop6_read mem host slot packet now read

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
    (family : reasm.Version) (now : U64) (frame : StackBoundary.Frame) :
    Option (Result (Option Address)) := do
  let old ← nativeWireAddress frame.nextHop
  let packet ← nativeWireSlice frame.bytes
  match family, old with
  | .V4, .V4 _ => some (nativeOwedPacketHop4 mem host packet now)
  | .V6, .V6 _ => some (nativeOwedPacketHop6 mem host packet now)
  | _, old => some (ok (some old))

/-- The IPv6 recheck's decision on a frame reads only what the choice of a route reads. -/
theorem nativeOwedFrameDecision6_reads (mem : Mem) {a b : HostState} (same : IpLayerHost.SameRouting a b)
    (now : U64) (frame : StackBoundary.Frame) :
    nativeOwedFrameDecision mem a .V6 now frame = nativeOwedFrameDecision mem b .V6 now frame := by
  have reads (host : HostState) : nativeOwedFrameDecision mem host .V6 now frame = (do
      let old ← nativeWireAddress frame.nextHop
      let packet ← nativeWireSlice frame.bytes
      match old with
      | .V4 _ => some (ok (some old))
      | .V6 _ => some (nativeOwedPacketHop6 mem host packet now)) := by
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
  obtain ⟨at_, inBounds, rfl⟩ := List.getElem_of_mem member
  obtain ⟨ms, bs, arenas⟩ := owed.slices
  obtain ⟨message, _, _, stored⟩ := arenas.slots at_ inBounds
  rw [stored]
  have fits : ((bs.val.drop ((ring.start.val + at_) % ring.count.val * ring.size.val)).take
      message.len.val).length ≤ Usize.max := by
    have := bs.property
    simp only [List.length_take, List.length_drop]
    omega
  exact ⟨message.hop, Slice.from _ fits, by unfold frameAt; rw [Slice.from_val]⟩

/-- What the native recheck decides of a frame: the route its octets give, when the pass is of
the hop's family, and the hop it has otherwise. -/
theorem nativeOwedFrameDecision_form (mem : Mem) (host : HostState) (family : reasm.Version)
    (now : U64) (hop : Address) (packet : Slice U8) (tos : Nat) :
    nativeOwedFrameDecision mem host family now ⟨addrOf hop, wire packet.val, tos⟩ =
      some (match family, hop with
        | .V4, .V4 _ => nativeOwedPacketHop4 mem host packet now
        | .V6, .V6 _ => nativeOwedPacketHop6 mem host packet now
        | _, old => ok (some old)) := by
  unfold nativeOwedFrameDecision
  dsimp only
  rw [nativeWireAddress_addrOf, nativeWireSlice_wire]
  cases family <;> cases hop <;> rfl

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
    nativeOwedFrameDecision mem base family now (frameAt message bs host.icmp.size.val slot.val) =
      some (Host.revalidated_owed_hop mem host family slot message.hop now) := by
  obtain ⟨packet, bytes, decision⟩ :=
    native_revalidated_owed_slot_read mem host family now ms bs hms hbs messageRoom byteRoom
      arenaBound slot active message metadata fits
  rw [decision]
  have addr := nativeWireAddress_addrOf message.hop
  have payload := nativeWireSlice_wire packet
  rw [bytes] at payload
  unfold nativeOwedFrameDecision
  change (do
    let old ← nativeWireAddress (addrOf message.hop)
    let packet ← nativeWireSlice (frameAt message bs host.icmp.size.val slot.val).bytes
    match family, old with
    | .V4, .V4 _ => some (nativeOwedPacketHop4 mem base packet now)
    | .V6, .V6 _ => some (nativeOwedPacketHop6 mem base packet now)
    | _, old => some (ok (some old))) = _
  rw [addr]
  simp only [payload]
  cases family <;> cases message.hop
  · exact congrArg some ((congrArg (fun h => nativeOwedPacketHop4 mem h packet now) sameHost).trans
      (nativeOwedPacketHop4_ring mem base host.icmp packet now)).symm
  · rfl
  · rfl
  · exact congrArg some ((congrArg (fun h => nativeOwedPacketHop6 mem h packet now) sameHost).trans
      (nativeOwedPacketHop6_ring mem base host.icmp packet now)).symm

end IpLayerDropTo
