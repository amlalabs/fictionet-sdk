import IpLayer.Lemmas.NativeOwedCheck
import IpLayer.Lemmas.Host.StaticRouteSelection
import IpLayer.Lemmas.V4.Base.Taken
import IpLayer.Lemmas.Host.SendsFrom4

/-! The recheck of the owed messages of either family always answers, with static
routes installed and `any_ip` on or off. What it leaves is read off its own decisions. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReroute
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerDropTo

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

local notation "HostState" => Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Mem" => memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6

/-- The frames the recheck of `family` at `clock` leaves of `frames`, by the
native decisions of `host`. -/
def nativeRechecked (mem : Mem) (host : HostState) (family : reasm.Version) (clock : U64)
    (frames : List StackBoundary.Frame) : List StackBoundary.Frame :=
  frames.filterMap fun packet => (nativeObservedHop mem host family clock packet).map
    fun hop => { packet with nextHop := addrOf hop }

private theorem sends_from6_answers (mem : Mem) (host : HostState)
    (addresses : Slice Cidr6) (table : Slice routes.Route6)
    (addressRead : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok addresses)
    (addressFits : host.v6_len.val ≤ addresses.length)
    (tableRead : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref host.routes6 = ok table)
    (source : U128) : ∃ answer, Host.sends_from6 mem host source = ok answer := by
  unfold Host.sends_from6
  obtain ⟨held, run, _⟩ := ok_of_spec (holds6_spec mem host addresses addressRead addressFits source)
  obtain ⟨taken, accepts, _⟩ :=
    IpLayerRoutes.any_ip_ours6_rfc mem host addresses table addressRead tableRead addressFits source
  rw [run, bind_ok]
  cases held
  · exact ⟨taken, accepts⟩
  · exact ⟨true, rfl⟩

/-- The decision for the IPv6 message in one slot is made. -/
theorem native_owed_hop6_answers (mem : Mem) (host : HostState)
    (addresses : Slice Cidr6) (table : Slice routes.Route6)
    (addressRead : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok addresses)
    (addressFits : host.v6_len.val ≤ addresses.length)
    (tableRead : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref host.routes6 = ok table)
    (packet : Slice U8) (clock : U64) :
    ∃ answer, nativeOwedPacketHop6 mem host packet clock = ok answer := by
  let cfg : Ipv6Config := ⟨fun _ => false, fun _ => true, fun _ => 0⟩
  obtain ⟨decoded, parse, _⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read cfg packet)
  unfold nativeOwedPacketHop6
  rw [parse, bind_ok]
  cases decoded with
  | none => exact ⟨none, rfl⟩
  | some header =>
    obtain ⟨sends, sendsRun⟩ := sends_from6_answers mem host addresses table addressRead addressFits
      tableRead header.source
    obtain ⟨_, _, routed⟩ := next_hop6_at_static_spec mem host addresses table addressRead
      addressFits tableRead header.destination clock
    obtain ⟨hop, hopRun, _⟩ := ok_of_spec routed
    by_cases unspecified : header.source = 0#u128 ∧ header.destination = mld.ALL_MLDV2_ROUTERS
    · exact ⟨hop, by simp [unspecified.1, unspecified.2, ← hopRun]⟩
    · cases sends
      · exact ⟨none, by simp [unspecified, sendsRun]⟩
      · exact ⟨hop, by simp [unspecified, sendsRun, hopRun]⟩

/-- The decisions of the IPv6 recheck are made at every slot, and are `nativeObservedHop`'s. -/
theorem native_observed_hop6_reads (mem : Mem) (host : HostState)
    (addresses : Slice Cidr6) (table : Slice routes.Route6)
    (addressRead : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok addresses)
    (addressFits : host.v6_len.val ≤ addresses.length)
    (tableRead : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref host.routes6 = ok table)
    (clock : U64) :
    NativeOwedCheckReads mem .V6 clock (fun packet => (nativeObservedHop mem host .V6 clock packet).map
      fun hop => { packet with nextHop := addrOf hop }) host := by
  intro other same ms bs slot message hms hbs room bytes arena active stored fits
  obtain ⟨packet, _, decides⟩ := native_revalidated_owed_slot_read mem other .V6
    clock ms bs hms hbs room bytes arena slot active message stored fits
  obtain ⟨chosen, run⟩ : ∃ chosen, Host.revalidated_owed_hop mem other .V6 slot message.hop
      clock = ok chosen := by
    rw [decides]
    cases message.hop with
    | V4 octets => exact ⟨_, rfl⟩
    | V6 octets =>
      rw [same]
      exact native_owed_hop6_answers mem _ addresses table addressRead addressFits tableRead packet _
  refine ⟨chosen, run, ?_⟩
  have decided := native_revalidated_owed_slot_decision mem host other same .V6
    clock ms bs hms hbs room bytes arena slot active message stored fits
  have observed : nativeObservedHop mem host .V6 clock
      (frameAt message bs other.icmp.size.val slot.val) = chosen := by
    unfold nativeObservedHop
    rw [decided, run]
    rfl
  simp only [observed]

/-- The IPv6 recheck answers, changes only the ring, keeps the ring's shape, and
leaves the frames its own decisions keep, in their order. -/
theorem native_revalidate6_answers (mem : Mem) (laws : MemLaws mem) (host : HostState)
    (addresses : Slice Cidr6) (table : Slice routes.Route6)
    (addressRead : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok addresses)
    (addressFits : host.v6_len.val ≤ addresses.length)
    (tableRead : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref host.routes6 = ok table)
    (now : U64) (frames : List StackBoundary.Frame) (owed : Owes mem host.icmp frames)
    (countBound : host.icmp.count.val + host.icmp.count.val ≤ Usize.max) :
    ∃ after, Host.revalidate_owed mem host now .V6 = ok after ∧
      after = { host with icmp := after.icmp } ∧
      after.icmp.count = host.icmp.count ∧ after.icmp.size = host.icmp.size ∧
      after.icmp.start = host.icmp.start ∧
      Owes mem after.icmp (nativeRechecked mem host .V6 (core.cmp.impls.OrdU64.max now host.now) frames) :=
  native_revalidate_owed_checked mem laws host now .V6 _
    (native_observed_hop6_reads mem host addresses table addressRead addressFits tableRead _) frames owed countBound

/-- `Host::sends_from4` answers. -/
theorem sends_from4_answers (mem : Mem) (host : HostState)
    (addresses : Slice Cidr4) (table : Slice routes.Route4)
    (addressRead : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok addresses)
    (addressFits : host.v4_len.val ≤ addresses.length)
    (tableRead : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref host.routes4 = ok table)
    (source : U32) : ∃ answer, Host.sends_from4 mem host source = ok answer :=
  IpLayerSendsFrom.sends_from4_total mem host addressRead addressFits tableRead source

/-- The decision for the IPv4 message in one slot is made. -/
theorem native_owed_hop4_answers (mem : Mem) (host : HostState)
    (addresses : Slice Cidr4) (table : Slice routes.Route4)
    (addressRead : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok addresses)
    (addressFits : host.v4_len.val ≤ addresses.length)
    (tableRead : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref host.routes4 = ok table)
    (packet : Slice U8) (clock : U64) :
    ∃ answer, nativeOwedPacketHop4 mem host packet clock = ok answer := by
  obtain ⟨decoded, parse, _⟩ := ok_of_spec (IpLayerV4.taken_spec packet)
  unfold nativeOwedPacketHop4
  rw [parse, bind_ok]
  cases decoded with
  | none => exact ⟨none, rfl⟩
  | some header =>
    obtain ⟨sends, sendsRun⟩ := sends_from4_answers mem host addresses table addressRead addressFits
      tableRead header.source
    obtain ⟨hop, hopRun⟩ := next_hop4_for_at_total mem host addresses table addressRead
      addressFits tableRead header.source header.destination header.tos clock
    have packs : ∃ answer, (match hop with
        | none => ok none
        | some gateway => do
          let address ← fictionet_core.addresses.Address.v4 gateway
          ok (some address) : Result (Option fictionet_core.addresses.Address)) = ok answer := by
      cases hop with
      | none => exact ⟨none, rfl⟩
      | some gateway =>
        exact ⟨some (.V4 (core.num.U32.to_be_bytes gateway)), by simp only [(addrOf_v4 gateway).1, bind_ok]⟩
    by_cases unspecified : header.source = 0#u32 ∧ header.protocol = igmp.PROTOCOL
    · simp only [unspecified, and_self, ↓reduceIte, bind_ok]
      rw [← unspecified.1, hopRun, bind_ok]
      exact packs
    · simp only [unspecified, ↓reduceIte, sendsRun, bind_ok]
      cases sends
      · exact ⟨none, rfl⟩
      · simp only [↓reduceIte, hopRun, bind_ok]
        exact packs

/-- The IPv4 recheck answers, changes only the ring, keeps the ring's shape, and
leaves the frames its own decisions keep, in their order. -/
theorem native_revalidate4_answers (mem : Mem) (laws : MemLaws mem) (host : HostState)
    (addresses : Slice Cidr4) (table : Slice routes.Route4)
    (addressRead : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok addresses)
    (addressFits : host.v4_len.val ≤ addresses.length)
    (tableRead : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref host.routes4 = ok table)
    (now : U64) (frames : List StackBoundary.Frame) (owed : Owes mem host.icmp frames)
    (countBound : host.icmp.count.val + host.icmp.count.val ≤ Usize.max) :
    ∃ after, Host.revalidate_owed mem host now .V4 = ok after ∧
      after = { host with icmp := after.icmp } ∧
      after.icmp.count = host.icmp.count ∧ after.icmp.size = host.icmp.size ∧
      after.icmp.start = host.icmp.start ∧
      Owes mem after.icmp (nativeRechecked mem host .V4 (core.cmp.impls.OrdU64.max now host.now) frames) := by
  refine native_revalidate_owed_checked mem laws host now .V4 _ ?_ frames owed countBound
  intro other same ms bs slot message hms hbs room bytes arena active stored fits
  obtain ⟨packet, _, decides⟩ := native_revalidated_owed_slot_read mem other .V4
    (core.cmp.impls.OrdU64.max now host.now) ms bs hms hbs room bytes arena slot active message stored fits
  obtain ⟨chosen, run⟩ : ∃ chosen, Host.revalidated_owed_hop mem other .V4 slot message.hop
      (core.cmp.impls.OrdU64.max now host.now) = ok chosen := by
    rw [decides]
    cases message.hop with
    | V6 octets => exact ⟨_, rfl⟩
    | V4 octets =>
      rw [same]
      exact native_owed_hop4_answers mem _ addresses table addressRead addressFits tableRead packet _
  refine ⟨chosen, run, ?_⟩
  have decided := native_revalidated_owed_slot_decision mem host other same .V4
    (core.cmp.impls.OrdU64.max now host.now) ms bs hms hbs room bytes arena slot active message stored fits
  have observed : nativeObservedHop mem host .V4 (core.cmp.impls.OrdU64.max now host.now)
      (frameAt message bs other.icmp.size.val slot.val) = chosen := by
    unfold nativeObservedHop
    rw [decided, run]
    rfl
  simp only [observed]

#print axioms native_revalidate4_answers
#print axioms native_revalidate6_answers

end IpLayerDropTo
