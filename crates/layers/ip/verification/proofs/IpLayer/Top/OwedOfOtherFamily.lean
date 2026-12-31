import IpLayer.Lemmas.NativeOwedAnswers
import IpLayer.Lemmas.Setters.KeepRedirect4
import IpLayer.Lemmas.Setters.SetGateway4Learned

/-! # A change of an IPv4 setting leaves the messages owed to IPv6 next hops

IP looks at the messages it owes again when a setting changes, each family with its own addresses and
routes. `revalidate_owed4_keeps6` says it of the recheck of the IPv4 messages, `set_gateway4_keeps6`
of `Ip::set_gateway4`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerQueue IpLayerDropTo IpLayerSetters

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

local notation "HostState" => Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "IpState" => Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Mem" => memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6

/-- The recheck of the IPv4 messages answers, and leaves the messages owed as they are when each goes
to an IPv6 next hop (16 octets). Only the ring they stand in may change. -/
theorem revalidate_owed4_keeps6 (mem : Mem) (laws : MemLaws mem) (host : HostState)
    {addresses : Slice Cidr4} {table : Slice routes.Route4}
    (addressRead : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok addresses)
    (addressFits : host.v4_len.val ≤ addresses.length)
    (tableRead : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref host.routes4 = ok table)
    (now : U64) {frames : List StackBoundary.Frame} (owed : Owes mem host.icmp frames)
    (sixes : ∀ frame ∈ frames, frame.nextHop.length = 16)
    (countBound : host.icmp.count.val + host.icmp.count.val ≤ Usize.max) :
    ∃ after, Host.revalidate_owed mem host now .V4 = ok after ∧ after = { host with icmp := after.icmp } ∧
      after.icmp.count = host.icmp.count ∧ after.icmp.most = host.icmp.most ∧ Owes mem after.icmp frames := by
  obtain ⟨after, run, frame, count, most, _, _, left⟩ := native_revalidate4_answers mem laws host addresses table
    addressRead addressFits tableRead now frames owed countBound
  have same : nativeRechecked mem host .V4 (core.cmp.impls.OrdU64.max now host.now) frames = frames := by
    refine recheckAll_same (fun packet member => ?_) fun packet member => ?_
    all_goals
      obtain ⟨hop, bytes, rfl⟩ := owed_frame_form owed (by first | exact member | exact (List.dropWhile_sublist _).subset member)
      cases hop with
      | V4 octets => exact absurd (sixes _ (by first | exact member | exact (List.dropWhile_sublist _).subset member)) (by simp [addrOf])
      | V6 octets => rw [nativeObservedHop_eq (nativeOwedFrameDecision_form ..)]; rfl
  exact ⟨after, run, frame, count, most, same ▸ left⟩

/-- `Ip::set_gateway4` with no Redirect handed in, on a host that holds none, answers: the host has the
new IPv4 router and no IPv4 route kept from the last lookup, and the messages owed stay when each goes
to an IPv6 next hop. Nothing else changes but the ring they stand in. -/
theorem set_gateway4_keeps6 (mem : Mem) (laws : MemLaws mem) (ip : IpState)
    {addresses : Slice Cidr4} {table : Slice routes.Route4}
    (addressRead : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref ip.host.v4 = ok addresses)
    (addressFits : ip.host.v4_len.val ≤ addresses.length)
    (tableRead : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref ip.host.routes4 = ok table)
    (unset : ip.host.redirect4_set = false) (now : U64) (gateway : U32)
    {frames : List StackBoundary.Frame} (owed : Owes mem ip.host.icmp frames)
    (sixes : ∀ frame ∈ frames, frame.nextHop.length = 16)
    (countBound : ip.host.icmp.count.val + ip.host.icmp.count.val ≤ Usize.max) :
    ∃ after, Ip.set_gateway4 mem ip now gateway none = ok after ∧
      after = { ip with host :=
        { ip.host with
          config := { ip.host.config with gateway4 := gateway }
          last4 := (0#u32, none), last4_until := core.num.U64.MAX
          icmp := after.host.icmp } } ∧
      after.host.icmp.count = ip.host.icmp.count ∧ after.host.icmp.most = ip.host.icmp.most ∧ Owes mem after.host.icmp frames := by
  obtain ⟨host, run, frame, count, left⟩ := revalidate_owed4_keeps6 mem laws
    { ip.host with
      config := { ip.host.config with gateway4 := gateway }
      last4 := (0#u32, none), last4_until := core.num.U64.MAX }
    addressRead addressFits tableRead now owed sixes countBound
  exact ⟨{ ip with host := host }, (set_gateway4_own ..).mpr
    ⟨none, ip.host, _, take_redirect4_unset mem ip.host now unset, rfl, run, rfl⟩,
    congrArg (fun h => { ip with host := h }) frame, count, left⟩

end IpLayerTop
