import IpLayer.Lemmas.Revalidate
import IpLayer.Lemmas.NativeOwedCheck
import IpLayer.Lemmas.Host.StaticRouteSelection
import IpLayer.Top.Form.SelectedRoute6

/-! Exact deterministic native characterization of `Host.revalidated_owed_hop` and the IPv6 pass of
`Host.revalidate_owed` with `any_ip` off, when both the installed IPv6 static-route table and the pending ICMP FIFO are
nonempty. Accounts for installed IPv6 route order (earlier matching
longest-prefix route wins ties), expiration at `max(now, host.now)`,
retain/rewrite/drop, quote bytes, unaffected IPv4 frames, and exact host
cache/state preservation (`updated = { host with icmp := updated.icmp }`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReroute IpLayerDropTo
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

section StaticRevalidation

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- Generalized per-frame revalidation against installed IPv6 addresses,
ordered static IPv6 routes, `effectiveNow`, and fallback `gateway`. -/
def revalidate_frame6_static (gateway : U128) (addresses : Addresses6)
    (rs : List routes.Route6) (effectiveNow : U64)
    (packet : StackBoundary.Frame) : Option StackBoundary.Frame :=
  if packet.nextHop.length = 4 then some packet
  else if 40 ≤ packet.bytes.length ∧ v6Version packet.bytes = 6 then
    let source : U128 := ⟨BitVec.ofNat 128 (v6Src packet.bytes)⟩
    let destination : U128 := ⟨BitVec.ofNat 128 (v6Dst packet.bytes)⟩
    if (source = 0#u128 ∧ destination = mld.ALL_MLDV2_ROUTERS) ∨
        addresses.held.any (fun address => decide (address.address = source)) = true then
      let effectiveGateway := (selectRoute6 rs destination effectiveNow).getD gateway
      (hop6Of effectiveGateway addresses destination).map fun hop =>
        { packet with nextHop := natBytes 16 hop.val }
    else none
  else none

theorem revalidate_frame6_static_ipv4 (gateway : U128) (addresses : Addresses6)
    (rs : List routes.Route6) (now : U64) (packet : StackBoundary.Frame)
    (hv4 : packet.nextHop.length = 4) :
    revalidate_frame6_static gateway addresses rs now packet = some packet := by
  simp only [revalidate_frame6_static, hv4, ↓reduceIte]

theorem revalidate_frame6_static_bytes (gateway : U128) (addresses : Addresses6)
    (rs : List routes.Route6) (now : U64) (packet out : StackBoundary.Frame)
    (h : revalidate_frame6_static gateway addresses rs now packet = some out) :
    out.bytes = packet.bytes := by
  unfold revalidate_frame6_static at h; dsimp only at h
  split at h
  · cases h; rfl
  · split at h
    · split at h
      · cases hhop : hop6Of ((selectRoute6 rs ⟨BitVec.ofNat 128 (v6Dst packet.bytes)⟩ now).getD gateway)
            addresses ⟨BitVec.ofNat 128 (v6Dst packet.bytes)⟩ with
        | none => simp only [hhop, Option.map_none, reduceCtorEq] at h
        | some hop => simp only [hhop, Option.map_some, Option.some.injEq] at h; rw [← h]
      · cases h
    · cases h

theorem revalidate_frame6_static_eq_when_no_routes (gateway : U128) (addresses : Addresses6)
    (now : U64) (packet : StackBoundary.Frame) :
    revalidate_frame6_static gateway addresses [] now packet =
      revalidate_frame6 gateway addresses packet := by
  simp only [revalidate_frame6_static, revalidate_frame6, selectRoute6_nil, Option.getD_none]

private theorem all_mldv2_routers_multicast : mld.ALL_MLDV2_ROUTERS.val / 2 ^ 120 = 255 := by
  unfold mld.ALL_MLDV2_ROUTERS; change 338963523518870617245727861364146307094 / 2 ^ 120 = 255; norm_num

/-- When no address is held (as in `Ip.configure6`), the only surviving IPv6
frame is unspecified-source MLDv2 multicast `ALL_MLDV2_ROUTERS`, whose
multicast delivery outranks both static IPv6 routes and `gateway6`. -/
theorem revalidate_frame6_static_eq_when_no_addrs (gateway : U128) (configured : List Cidr6)
    (rs : List routes.Route6) (now : U64) (packet : StackBoundary.Frame) :
    revalidate_frame6_static gateway ⟨[], configured⟩ rs now packet =
      revalidate_frame6 gateway ⟨[], configured⟩ packet := by
  unfold revalidate_frame6_static revalidate_frame6; split
  · rfl
  · split
    · simp only [List.any_nil, Bool.false_eq_true, or_false]; split
      · rename_i hMld
        have hMult : (⟨BitVec.ofNat 128 (v6Dst packet.bytes)⟩ : U128).val / 2 ^ 120 = 255 := by
          rw [hMld.2]; exact all_mldv2_routers_multicast
        simp only [hop6Of, hMult, true_or, ↓reduceIte]
      · rfl
    · rfl

/-- The native recheck is `revalidate_frame6_static` with `any_ip` off. -/
theorem revalidate_frame6_static_reads
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addresses : Slice Cidr6) (table : Slice routes.Route6)
    (addressRead : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok addresses)
    (addressFits : host.v6_len.val ≤ addresses.length)
    (tableRead : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref host.routes6 = ok table)
    (anyOff : host.config.any_ip = false) (now : U64) :
    NativeOwedCheckReads mem .V6 now (revalidate_frame6_static host.config.gateway6
      ⟨addresses.val.take host.v6_len.val, configuredCidrs host.six⟩
        (triedOrder (·.prefix_len) host.default6.val (table.val.take host.routes6_len.val)) now) host :=
  recheck6_reads (sends := fun source => (addresses.val.take host.v6_len.val).any fun cidr => decide (cidr.address = source))
    (fun source => by
      obtain ⟨held, run, rfl⟩ := ok_of_spec (holds6_spec mem host addresses addressRead addressFits source)
      unfold Host.sends_from6
      rw [run, bind_ok]
      split
      · simp_all
      · simp_all [IpLayerAnyIpOff.any_ip_ours6_off mem host source anyOff])
    fun destination => next_hop6_at_static_exact mem host addresses table addressRead addressFits tableRead destination now

/-- Exact postcondition of the IPv6 pass of `Host.revalidate_owed` with arbitrary installed
IPv6 static routes: only `host.icmp` changes (`icmp_only`), ring geometry is
preserved, and `updated.icmp` owes the exact ordered FIFO at `max(now, host.now)`. -/
structure RevalidatedOwed6Static
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (addresses : Slice Cidr6) (table : Slice routes.Route6)
    (fs : List StackBoundary.Frame) (updated : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  revalidate_eq : Host.revalidate_owed mem host now .V6 = ok updated
  icmp_only : updated = { host with icmp := updated.icmp }
  count_eq : updated.icmp.count = host.icmp.count
  size_eq : updated.icmp.size = host.icmp.size
  start_eq : updated.icmp.start = host.icmp.start
  owes : Owes mem updated.icmp
    (fs.filterMap (revalidate_frame6_static host.config.gateway6
      ⟨addresses.val.take host.v6_len.val, configuredCidrs host.six⟩
      (triedOrder (·.prefix_len) host.default6.val (table.val.take host.routes6_len.val)) (core.cmp.impls.OrdU64.max now host.now)))

/-- Exact theorem for the IPv6 pass of `Host.revalidate_owed`, `any_ip` off, under the existing storage and
bounds assumptions, without requiring `host.routes6_len = 0`. -/
theorem revalidate_owed6_static_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (laws : MemLaws mem)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (addresses : Slice Cidr6) (table : Slice routes.Route6)
    (addressRead : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok addresses)
    (addressFits : host.v6_len.val ≤ addresses.length)
    (tableRead : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref host.routes6 = ok table)
    (anyOff : host.config.any_ip = false)
    (fs : List StackBoundary.Frame) (owed : Owes mem host.icmp fs)
    (countBound : host.icmp.count.val + host.icmp.count.val ≤ Usize.max) :
    ∃ (updated : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6),
      RevalidatedOwed6Static mem host now addresses table fs updated := by
  obtain ⟨updated, run, frame, count, size, start, owes⟩ := native_revalidate_owed_checked mem laws
    host now .V6 (revalidate_frame6_static host.config.gateway6
        ⟨addresses.val.take host.v6_len.val, configuredCidrs host.six⟩
      (triedOrder (·.prefix_len) host.default6.val (table.val.take host.routes6_len.val)) (core.cmp.impls.OrdU64.max now host.now))
    (revalidate_frame6_static_reads mem host addresses table addressRead addressFits tableRead anyOff _)
    fs owed countBound
  exact ⟨updated, run, frame, count, size, start, owes⟩

end StaticRevalidation

#print axioms selectRoute6_nil
#print axioms selectRoute6_nonzero
#print axioms selectRoute6_expired_cons
#print axioms selectRoute6_tie_first_wins
#print axioms lookup6_eq_selectRoute6
#print axioms revalidate_frame6_static_ipv4
#print axioms revalidate_frame6_static_bytes
#print axioms revalidate_frame6_static_eq_when_no_routes
#print axioms revalidate_frame6_static_eq_when_no_addrs
#print axioms revalidate_frame6_static_reads
#print axioms revalidate_owed6_static_spec

end StackGlue.Poll
