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

set_option autoImplicit false

namespace IpLayerTop

section StaticRevalidation

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- Generalized per-frame revalidation against installed IPv6 addresses,
ordered static IPv6 routes, `effectiveNow`, and fallback `gateway`. The rest of a datagram that has `begun` to
leave keeps its hop as in `revalidate_frame6`. -/
def revalidate_frame6_static (gateway : U128) (addresses : Addresses6)
    (rs : List routes.Route6) (effectiveNow : U64) (begun : Bool)
    (packet : StackBoundary.Frame) : Option StackBoundary.Frame :=
  if packet.nextHop.length = 4 then some packet
  else if 40 ≤ packet.bytes.length ∧ v6Version packet.bytes = 6 then
    let source : U128 := ⟨BitVec.ofNat 128 (v6Src packet.bytes)⟩
    let destination : U128 := ⟨BitVec.ofNat 128 (v6Dst packet.bytes)⟩
    if (source = 0#u128 ∧ destination = mld.ALL_MLDV2_ROUTERS) ∨
        addresses.held.any (fun address => decide (address.address = source)) = true then
      let effectiveGateway := (selectRoute6 rs destination effectiveNow).getD gateway
      if begun then some packet else (hop6Of effectiveGateway addresses destination).map fun hop =>
        { packet with nextHop := natBytes 16 hop.val }
    else none
  else none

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
      ⟨addresses.val.take host.v6_len.val, configuredCidrs host.six, duplicateCidrs host.six⟩
        (triedOrder (·.prefix_len) host.default6.val (table.val.take host.routes6_len.val)) now) host :=
  recheck6_reads
    (sends := fun source => (addresses.val.take host.v6_len.val).any fun cidr => decide (cidr.address = source))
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
  most_eq : updated.icmp.most = host.icmp.most
  size_eq : updated.icmp.size = host.icmp.size
  start_eq : updated.icmp.start = host.icmp.start
  owes : Owes mem updated.icmp
    (IpLayerTop.recheckAll (revalidate_frame6_static host.config.gateway6
      ⟨addresses.val.take host.v6_len.val, configuredCidrs host.six, duplicateCidrs host.six⟩
      (triedOrder (·.prefix_len) host.default6.val (table.val.take host.routes6_len.val)) (core.cmp.impls.OrdU64.max now host.now)) fs)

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
  obtain ⟨updated, run, frame, count, most, size, start, owes⟩ := native_revalidate_owed_checked mem laws
    host now .V6 (revalidate_frame6_static host.config.gateway6
        ⟨addresses.val.take host.v6_len.val, configuredCidrs host.six, duplicateCidrs host.six⟩
      (triedOrder (·.prefix_len) host.default6.val (table.val.take host.routes6_len.val)) (core.cmp.impls.OrdU64.max now host.now))
    (revalidate_frame6_static_reads mem host addresses table addressRead addressFits tableRead anyOff _)
    fs owed countBound
  exact ⟨updated, run, frame, count, most, size, start, owes⟩

end StaticRevalidation

end IpLayerTop
