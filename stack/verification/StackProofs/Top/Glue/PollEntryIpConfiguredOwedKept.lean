import StackProofs.Top.Glue.PollEntryIpConfiguredState
import IpLayer.Lemmas.NativeOwedAnswers
import IpLayer.Lemmas.NativeOwedSourceAdmission
import StackProofs.Top.Glue.PollNativeConfigureGateway

/-! The messages a configuration still owes: each has the octets and the Type of Service
it had and stays in its family, and an IPv6 one goes to the first hop of its path when no
static IPv6 route is installed. `any_ip` may be on or off. -/

open Aeneas Aeneas.Std Result
open fictionet_core.addresses (Address)
open fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerV6 IpLayerReroute IpLayerDropTo
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

section Decision

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
  {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

private theorem addrOf_v4_length (octets : Array U8 4#usize) : (addrOf (.V4 octets)).length = 4 := by
  simp [addrOf, wire_length]

private theorem addrOf_v6_length (octets : Array U8 16#usize) : (addrOf (.V6 octets)).length ≠ 4 := by
  simp [addrOf, wire_length]

/-- The IPv4 recheck leaves the next hop of an IPv6 message as it was. -/
theorem native_recheck4_family {clock : U64} {frame : StackBoundary.Frame} {hop : Address}
    (kept : nativeObservedHop mem host .V4 clock frame = some hop) (six : frame.nextHop.length ≠ 4) :
    (addrOf hop).length ≠ 4 := by
  unfold nativeObservedHop nativeOwedFrameDecision at kept
  split at kept
  · rename_i answer decided
    obtain ⟨old, read, decided⟩ := Option.bind_eq_some_iff.mp decided
    obtain ⟨_, _, decided⟩ := Option.bind_eq_some_iff.mp decided
    have read' : (if v4 : (frame.nextHop.map fun octet => (⟨octet.toBitVec⟩ : U8)).length = (4#usize : Usize).val
        then some (Address.V4 (Array.from _ v4))
        else if v6 : (frame.nextHop.map fun octet => (⟨octet.toBitVec⟩ : U8)).length = (16#usize : Usize).val
        then some (Address.V6 (Array.from _ v6)) else none) = some old := read
    split at read'
    · rename_i four; exact absurd (by simpa using four) six
    · split at read'
      · cases read'
        cases decided
        cases kept
        exact addrOf_v6_length _
      · cases read'
  · cases kept

/-- What the IPv6 recheck keeps is an IPv4 message, or one its own decision keeps. -/
theorem native_recheck6_kept {clock : U64} {frame : StackBoundary.Frame} {hop : Address}
    (answers : ∀ packet, ∃ answer, nativeOwedPacketHop6 mem host packet clock = ok answer)
    (kept : nativeObservedHop mem host .V6 clock frame = some hop) :
    (frame.nextHop.length = 4 ∧ (addrOf hop).length = 4) ∨
      (frame.nextHop.length ≠ 4 ∧ ∃ packet : Slice U8, wire packet.val = frame.bytes ∧
        nativeOwedPacketHop6 mem host packet clock = ok (some hop)) := by
  unfold nativeObservedHop nativeOwedFrameDecision at kept
  split at kept
  · rename_i answer decided
    obtain ⟨old, read, decided⟩ := Option.bind_eq_some_iff.mp decided
    obtain ⟨packet, octets, decided⟩ := Option.bind_eq_some_iff.mp decided
    cases old with
    | V4 old =>
      left
      have read' : (if v4 : (frame.nextHop.map fun octet => (⟨octet.toBitVec⟩ : U8)).length = (4#usize : Usize).val
          then some (Address.V4 (Array.from _ v4))
          else if v6 : (frame.nextHop.map fun octet => (⟨octet.toBitVec⟩ : U8)).length = (16#usize : Usize).val
          then some (Address.V6 (Array.from _ v6)) else none) = some (.V4 old) := read
      cases decided
      cases kept
      refine ⟨?_, addrOf_v4_length _⟩
      split at read'
      · rename_i four; simpa using four
      · split at read' <;> cases read'
    | V6 old =>
      right
      have read' : (if v4 : (frame.nextHop.map fun octet => (⟨octet.toBitVec⟩ : U8)).length = (4#usize : Usize).val
          then some (Address.V4 (Array.from _ v4))
          else if v6 : (frame.nextHop.map fun octet => (⟨octet.toBitVec⟩ : U8)).length = (16#usize : Usize).val
          then some (Address.V6 (Array.from _ v6)) else none) = some (.V6 old) := read
      have family : frame.nextHop.length ≠ 4 := by
        intro four
        split at read'
        · cases read'
        · rename_i other; exact other (by simpa using four)
      have octets' : (if fits : (frame.bytes.map fun octet => (⟨octet.toBitVec⟩ : U8)).length ≤ Usize.max
          then some (Slice.from _ fits) else none) = some packet := octets
      refine ⟨family, packet, ?_, ?_⟩
      · split at octets'
        · cases octets'
          simp [wire, Function.comp_def]
        · cases octets'
      · have same := Option.some.inj decided
        subst same
        obtain ⟨answer, run⟩ := answers packet
        rw [run] at kept ⊢
        exact congrArg ok kept
  · cases kept

end Decision

variable {R MB : Usize}

private theorem owed6_answers {ip : StackDriven.IpState R MB} (ring) (bounds : IpLiveBounds ip)
    (clock : U64) (packet : Slice U8) : ∃ answer,
      nativeOwedPacketHop6 (StackEffect.Tx.ipMem R MB) { ip.host with icmp := ring } packet clock = ok answer :=
  native_owed_hop6_answers _ _ ip.host.v6.to_slice ip.host.routes6.to_slice rfl
    (by simpa [Array.to_slice, Slice.length] using bounds.v6Len) rfl packet clock

/-- An IPv6 message the recheck keeps is an IPv6 packet, and goes where the host sends
its destination now. -/
theorem native_recheck6_route {ip : StackDriven.IpState R MB} (ring)
    (bounds : IpLiveBounds ip) {clock : U64} {frame : StackBoundary.Frame} {hop : Address}
    (kept : nativeObservedHop (StackEffect.Tx.ipMem R MB) { ip.host with icmp := ring } .V6 clock frame = some hop)
    (six : frame.nextHop.length ≠ 4) :
    40 ≤ frame.bytes.length ∧ v6Version frame.bytes = 6 ∧
      ∃ (destination : U128) (staticGateway : Option U128) (next : U128),
        destination.val = v6Dst frame.bytes ∧
        LongestPrefixRoute6
          ((liveRoutes6 ip).map fun r => ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩)
          destination.bv clock.val (staticGateway.map UScalar.bv) ∧
        hop6Of (staticGateway.getD (liveGateway6 ip)) (liveAddresses6 ip) destination = some next ∧
        addrOf hop = natBytes 16 next.val := by
  rcases native_recheck6_kept (owed6_answers ring bounds clock) kept with ⟨four, _⟩ | ⟨_, packet, octets, run⟩
  · exact absurd four six
  · obtain ⟨header, parse, _, routed⟩ := native_owed_hop6_admission _
      ((nativeOwedPacketHop6_ring _ ip.host ring packet clock).symm.trans run)
    obtain ⟨decoded, parse', meaning⟩ := ok_of_spec
      (Ipv6Write.ipv6_fixed_read ⟨fun _ => false, fun _ => true, fun _ => 0⟩ packet)
    have same : decoded = some header := Result.ok_injective (parse'.symm.trans parse)
    subst same
    have bytes : (packet.val.map fun x => ⟨x.bv⟩) = frame.bytes := octets
    rw [bytes] at meaning
    obtain ⟨long, version, _, _, _, _, destination⟩ := meaning
    obtain ⟨static, longest, lookup⟩ := ip_next_hop6_live_lookup bounds header.destination clock
    have answer := Result.ok_injective (lookup.symm.trans routed)
    obtain ⟨next, chosen, packed⟩ := Option.map_eq_some_iff.mp answer
    exact ⟨long, version, header.destination, static, next, destination, longest, chosen,
      by rw [← packed]; exact (addrOf_v6 next).2⟩

/-- With no static IPv6 route installed, an IPv6 message the recheck keeps goes to a
first hop of its path. -/
theorem native_recheck6_owed_ok {ip : StackDriven.IpState R MB} (ring)
    (bounds : IpLiveBounds ip) (noRoutes : liveRoutes6 ip = [])
    {c : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {redirect : Option (U32 × U32 × U8 × U32)} (router : liveGateway6 ip = c.gateway6)
    {clock : U64} {frame : StackBoundary.Frame} {hop : Address}
    (kept : nativeObservedHop (StackEffect.Tx.ipMem R MB) { ip.host with icmp := ring } .V6 clock frame = some hop)
    (six : frame.nextHop.length ≠ 4)
    (onWire : frame.bytes.length ≤ c.mtu.val ∧ frame.tos = 0) :
    OwedFrameOk c e4 (liveAddresses6 ip) g4 g6 redirect { frame with nextHop := addrOf hop } := by
  obtain ⟨long, version, destination, static, next, names, longest, chosen, packed⟩ :=
    native_recheck6_route ring bounds kept six
  have none_ : static = none := by
    cases static with
    | none => rfl
    | some gateway => simp [noRoutes, LongestPrefixRoute6] at longest
  subst none_
  have chosen : hop6Of c.gateway6 (liveAddresses6 ip) destination = some next := by
    rw [← router]; exact chosen
  have isSix : decide (frame.bytes.length ≥ 40 ∧ byteAt frame.bytes 0 / 16 = 6) = true :=
    decide_eq_true ⟨long, version⟩
  have key : Whole.key6 frame.bytes =
      ⟨true, source6 frame.bytes, natBytes 16 destination.val, trafficClass6 frame.bytes⟩ := by
    unfold Whole.key6; rw [IpLayerV6.destination6_eq _ long, names]
  refine ⟨onWire.1, onWire.2, (fun other => by rw [isSix] at other; cases other), fun st paths => ?_⟩
  have route := firstHop6_of_hop6 c e4 (liveAddresses6 ip) g4 g6 redirect st paths
    (source6 frame.bytes) destination (trafficClass6 frame.bytes)
  rw [chosen] at route
  simpa only [isSix, ↓reduceIte, key, packed] using route

section Configuration

variable {before out : Stack R MB}
  {addrs4 : Array Cidr4 8#usize} {len4 : Usize} {addrs6 : Array Cidr6 8#usize} {len6 : Usize}
  {routing : fictionet_layer_ip.given.Routing}

/-- A message still owed is one that was owed, with perhaps another next hop, which the
IPv6 recheck gave it or left. -/
private theorem rechecked_origin (stages : NativeStackConfigureStages before addrs4 len4 addrs6 len6 routing out)
    {frames : List StackBoundary.Frame} {frame : StackBoundary.Frame} (owed : frame ∈ stages.rechecked frames) :
    ∃ old ∈ frames, ∃ first last,
      nativeObservedHop (StackEffect.Tx.ipMem R MB) stages.gw.kept .V4
        (core.cmp.impls.OrdU64.max before.last_now before.ip.host.now) old = some first ∧
      nativeObservedHop (StackEffect.Tx.ipMem R MB) { out.ip.host with icmp := stages.gatewaySet.host.icmp } .V6
        (core.cmp.impls.OrdU64.max before.last_now before.ip.host.now) { old with nextHop := addrOf first } =
          some last ∧
      frame = { old with nextHop := addrOf last } := by
  obtain ⟨middle, inMiddle, second⟩ := List.mem_filterMap.mp owed
  obtain ⟨last, chosen, rfl⟩ := Option.map_eq_some_iff.mp second
  obtain ⟨old, inside, first⟩ := List.mem_filterMap.mp inMiddle
  obtain ⟨hop, chose, rfl⟩ := Option.map_eq_some_iff.mp first
  exact ⟨old, inside, hop, last, chose, chosen, rfl⟩

/-- A message still owed has the octets and the Type of Service it had. -/
theorem NativeStackConfigureStages.rechecked_octets
    (stages : NativeStackConfigureStages before addrs4 len4 addrs6 len6 routing out)
    {frames : List StackBoundary.Frame} {frame : StackBoundary.Frame} (owed : frame ∈ stages.rechecked frames) :
    ∃ old ∈ frames, frame.bytes = old.bytes ∧ frame.tos = old.tos := by
  obtain ⟨old, inside, _, _, _, _, rfl⟩ := rechecked_origin stages owed
  exact ⟨old, inside, rfl, rfl⟩

/-- Where no IPv4 message was owed, none is. -/
theorem NativeStackConfigureStages.rechecked_six
    (stages : NativeStackConfigureStages before addrs4 len4 addrs6 len6 routing out)
    (bounds : IpLiveBounds out.ip) {frames : List StackBoundary.Frame}
    (six : ∀ old ∈ frames, old.nextHop.length ≠ 4) :
    ∀ frame ∈ stages.rechecked frames, frame.nextHop.length ≠ 4 := by
  intro frame owed
  obtain ⟨old, inside, first, last, chose, chosen, rfl⟩ := rechecked_origin stages owed
  obtain ⟨_, _, _, _, next, _, _, _, packed⟩ :=
    native_recheck6_route (ip := out.ip) _ bounds chosen (native_recheck4_family chose (six old inside))
  show (addrOf last).length ≠ 4
  rw [packed, length_natBytes]
  decide

/-- With no static IPv6 route installed, an IPv6 message still owed goes to a first hop
of its path. -/
theorem NativeStackConfigureStages.rechecked_owed_ok
    (stages : NativeStackConfigureStages before addrs4 len4 addrs6 len6 routing out)
    (bounds : IpLiveBounds out.ip) (noRoutes : liveRoutes6 out.ip = [])
    {c : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {redirect : Option (U32 × U32 × U8 × U32)} (router : liveGateway6 out.ip = c.gateway6)
    {frames : List StackBoundary.Frame}
    (onWire : ∀ old ∈ frames, old.bytes.length ≤ c.mtu.val ∧ old.tos = 0) :
    ∀ frame ∈ stages.rechecked frames, frame.nextHop.length ≠ 4 →
      OwedFrameOk c e4 (liveAddresses6 out.ip) g4 g6 redirect frame := by
  intro frame owed six
  obtain ⟨old, inside, first, last, _, chosen, rfl⟩ := rechecked_origin stages owed
  rcases native_recheck6_kept (owed6_answers (ip := out.ip) _ bounds _) chosen with ⟨_, four⟩ | ⟨family, _⟩
  · exact absurd four six
  · exact native_recheck6_owed_ok (ip := out.ip) (frame := { old with nextHop := addrOf first }) _ bounds
      noRoutes router chosen family (onWire old inside)

end Configuration

#print axioms native_recheck6_route
#print axioms native_recheck6_owed_ok
#print axioms NativeStackConfigureStages.rechecked_octets
#print axioms NativeStackConfigureStages.rechecked_six
#print axioms NativeStackConfigureStages.rechecked_owed_ok

end StackGlue.Poll
