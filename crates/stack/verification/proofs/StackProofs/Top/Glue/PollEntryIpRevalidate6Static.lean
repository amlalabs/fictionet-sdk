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

private theorem revalidated_owed_hop_static_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addresses : Slice Cidr6) (table : Slice routes.Route6)
    (addressRead : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok addresses)
    (addressFits : host.v6_len.val ≤ addresses.length)
    (tableRead : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref host.routes6 = ok table)
    (anyOff : host.config.any_ip = false)
    (place : Usize) (old : fictionet_core.addresses.Address) (now : U64)
    (packet : Slice U8) (decoded : Option fictionet_proto_ip.ipv6.Fixed)
    (read : icmp.Icmp.message_bytes mem host.icmp place = ok packet)
    (parse : fictionet_proto_ip.ipv6.fixed packet = ok decoded) :
    Host.revalidated_owed_hop mem host .V6 place old now =
      ok (match old with
      | .V4 octets => some (.V4 octets)
      | .V6 _ => decoded.bind fun header =>
        if (header.source = 0#u128 ∧ header.destination = mld.ALL_MLDV2_ROUTERS) ∨
            ((addresses.val.take host.v6_len.val).any (fun c => decide (c.address = header.source))) = true
        then (hop6Of
            ((selectRoute6 (triedOrder (·.prefix_len) host.default6.val (table.val.take host.routes6_len.val))
              header.destination now).getD host.config.gateway6)
            ⟨addresses.val.take host.v6_len.val, configuredCidrs host.six⟩ header.destination).map
          (fun hop => .V6 (core.num.U128.to_be_bytes hop))
        else none) := by
  cases old with
  | V4 octets => simp only [Host.revalidated_owed_hop]
  | V6 octets =>
    simp only [Host.revalidated_owed_hop, Host.owed_hop6, read, bind_ok, parse]
    cases decoded with
    | none => simp only [Option.bind_none]
    | some header =>
      simp only [Option.bind_some]
      have routed := next_hop6_at_static_exact mem host addresses table addressRead addressFits tableRead
        header.destination now
      obtain ⟨held, heldRun, heldExact⟩ :=
        ok_of_spec (holds6_spec mem host addresses addressRead addressFits header.source)
      have sends : Host.sends_from6 mem host header.source = ok held := by
        unfold Host.sends_from6
        rw [heldRun, bind_ok]
        cases held with
        | true => rfl
        | false => exact IpLayerAnyIpOff.any_ip_ours6_off mem host header.source anyOff
      by_cases source : header.source = 0#u128 <;>
        by_cases routers : header.destination = mld.ALL_MLDV2_ROUTERS <;>
        cases held <;>
        simp_all

/-- Exact per-frame native `Host.revalidated_owed_hop` specification without
requiring `host.routes6_len = 0`, with `any_ip` off. -/
theorem revalidated_frame6_static_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addresses : Slice Cidr6) (table : Slice routes.Route6)
    (addressRead : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok addresses)
    (addressFits : host.v6_len.val ≤ addresses.length)
    (tableRead : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref host.routes6 = ok table)
    (anyOff : host.config.any_ip = false)
    (ms : Slice icmp.Message) (bs : Slice U8)
    (hms : mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref host.icmp.queue = ok ms)
    (hbs : mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref host.icmp.bytes = ok bs)
    (messageRoom : host.icmp.count.val ≤ ms.length)
    (byteRoom : host.icmp.count.val * host.icmp.size.val ≤ bs.length)
    (arenaBound : host.icmp.count.val * host.icmp.size.val ≤ Usize.max)
    (slot : Usize) (active : slot.val < host.icmp.count.val) (message : icmp.Message)
    (metadata : ms.val[slot.val]? = some message) (size : message.len.val ≤ host.icmp.size.val)
    (now : U64) : ∃ chosen,
      Host.revalidated_owed_hop mem host .V6 slot message.hop now = ok chosen ∧
      let packet := frameAt message bs host.icmp.size.val slot.val
      chosen.map (fun hop => { packet with nextHop := addrOf hop }) =
        revalidate_frame6_static host.config.gateway6 ⟨addresses.val.take host.v6_len.val, configuredCidrs host.six⟩
          (triedOrder (·.prefix_len) host.default6.val (table.val.take host.routes6_len.val)) now packet := by
  let packet := frameAt message bs host.icmp.size.val slot.val
  have nextHop : packet.nextHop = addrOf message.hop := rfl
  cases family : message.hop with
  | V4 octets =>
    have length : packet.nextHop.length = 4 := by
      rw [nextHop, family]; simp only [addrOf, wire_length, octets.property]; rfl
    refine ⟨some (.V4 octets), ?_, ?_⟩
    · simp only [Host.revalidated_owed_hop]
    · change (some { packet with nextHop := addrOf (.V4 octets) }) =
        revalidate_frame6_static _ _ _ _ packet
      simp only [revalidate_frame6_static, length, ↓reduceIte]
      have same : addrOf (.V4 octets) = packet.nextHop := by rw [nextHop, family]
      rw [same]
  | V6 octets =>
    have length : packet.nextHop.length ≠ 4 := by
      rw [nextHop, family]; simp only [addrOf, wire_length, octets.property]; decide
    obtain ⟨saved, read, payload⟩ := message_bytes_spec mem host.icmp ms bs hms hbs
      messageRoom byteRoom arenaBound slot active message metadata size
    let cfg : Ipv6Config := ⟨fun _ => false, fun _ => true, fun _ => 0⟩
    obtain ⟨decoded, parse, parsed⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read cfg saved)
    have run := revalidated_owed_hop_static_spec mem host addresses table addressRead addressFits
      tableRead anyOff slot (.V6 octets) now saved decoded read parse
    refine ⟨_, run, ?_⟩
    change Option.map (fun hop => { packet with nextHop := addrOf hop }) _ = revalidate_frame6_static _ _ _ _ packet
    simp only [revalidate_frame6_static, length, ↓reduceIte]
    have parsedPayload : (saved.val.map fun x => ⟨x.bv⟩) = packet.bytes := payload
    rw [parsedPayload] at parsed
    cases decoded with
    | none =>
      have invalid : ¬ (40 ≤ packet.bytes.length ∧ v6Version packet.bytes = 6) := by
        rintro ⟨enough, version⟩; rcases parsed with ⟨short, _⟩ | ⟨_, wrong⟩
        · exact (Nat.not_lt_of_ge enough) short
        · exact wrong.2 version
      simp only [invalid, ↓reduceIte, Option.bind_none, Option.map_none]
    | some header =>
      obtain ⟨enough, version, _, _, _, source, destination⟩ := parsed
      have sourceEq : (⟨BitVec.ofNat 128 (v6Src packet.bytes)⟩ : U128) = header.source := by rw [← source, U128.BitVec_ofNat_val]
      have destinationEq : (⟨BitVec.ofNat 128 (v6Dst packet.bytes)⟩ : U128) = header.destination := by rw [← destination, U128.BitVec_ofNat_val]
      simp only [Option.bind_some, enough, version, true_and, ↓reduceIte, sourceEq, destinationEq]
      split
      · cases route : hop6Of ((selectRoute6 (triedOrder (·.prefix_len) host.default6.val (table.val.take host.routes6_len.val))
            header.destination now).getD host.config.gateway6)
            ⟨addresses.val.take host.v6_len.val, configuredCidrs host.six⟩ header.destination with
        | none => simp only [Option.map_none]
        | some hop => simp only [Option.map_some, (addrOf_v6 hop).2]
      · simp only [Option.map_none]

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
    (fun other same ms bs slot message hms hbs room bytes arena active stored fits => by
      rw [same] at hms hbs room bytes arena active fits ⊢
      exact revalidated_frame6_static_spec mem { host with icmp := other.icmp } addresses table
        addressRead addressFits tableRead anyOff ms bs hms hbs room bytes arena slot active message
        stored fits _)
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
#print axioms revalidated_frame6_static_spec
#print axioms revalidate_owed6_static_spec

end StackGlue.Poll
