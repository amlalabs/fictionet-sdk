import IpLayer.Lemmas.Host.NoRoutes
import IpLayer.Lemmas.NativeOwedCheck

/-! # Revalidating the owed IPv6 messages against the current routes -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReroute
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerDropTo

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The queue keeps unchanged IPv4 frames, and rechecks each retained IPv6
packet's saved source and current route. The rest of a datagram that has `begun` to leave keeps the hop it had. -/
def revalidate_frame6 (gateway : U128) (addresses : Addresses6) (begun : Bool)
    (packet : StackBoundary.Frame) : Option StackBoundary.Frame :=
  if packet.nextHop.length = 4 then some packet
  else if 40 ≤ packet.bytes.length ∧ v6Version packet.bytes = 6 then
    let source : U128 := ⟨BitVec.ofNat 128 (v6Src packet.bytes)⟩
    let destination : U128 := ⟨BitVec.ofNat 128 (v6Dst packet.bytes)⟩
    if (source = 0#u128 ∧ destination = mld.ALL_MLDV2_ROUTERS) ∨
        addresses.held.any (fun address => decide (address.address = source)) = true then
      if begun then some packet else (hop6Of gateway addresses destination).map fun hop =>
          { packet with nextHop := natBytes 16 hop.val }
    else none
  else none

theorem revalidate_frame6_bytes {gateway : U128} {addresses : Addresses6} (begun : Bool) (f f' : StackBoundary.Frame)
    (kept : revalidate_frame6 gateway addresses begun f = some f') : f'.bytes = f.bytes := by
  unfold revalidate_frame6 at kept
  split at kept
  · cases kept; rfl
  split at kept
  · dsimp only at kept
    split at kept
    · split at kept
      · cases kept; rfl
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp kept; rfl
    · cases kept
  · cases kept

/-- The rest of a datagram that has begun to leave stays as it is, if it stays. -/
theorem revalidate_frame6_begun {gateway : U128} {addresses : Addresses6} {f left : StackBoundary.Frame}
    (stays : revalidate_frame6 gateway addresses true f = some left) : left = f := by
  unfold revalidate_frame6 at stays
  grind

/-- The IPv6 recheck, by the sources the host sends from and the routes it chooses. -/
theorem recheck6_reads {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {now : U64} {sends : U128 → Bool} {route : U128 → Option U128}
    (sendsRun : ∀ source, Host.sends_from6 mem host source = ok (sends source))
    (routed : ∀ destination, Host.next_hop6_at mem host destination now =
      ok ((route destination).map fun hop => .V6 (core.num.U128.to_be_bytes hop))) :
    NativeOwedCheckReads mem .V6 now (fun begun packet =>
      if packet.nextHop.length = 4 then some packet
      else if 40 ≤ packet.bytes.length ∧ v6Version packet.bytes = 6 then
        let source : U128 := ⟨BitVec.ofNat 128 (v6Src packet.bytes)⟩
        let destination : U128 := ⟨BitVec.ofNat 128 (v6Dst packet.bytes)⟩
        if (source = 0#u128 ∧ destination = mld.ALL_MLDV2_ROUTERS) ∨ sends source = true then
          if begun then some packet else (route destination).map fun hop => { packet with nextHop := natBytes 16 hop.val }
        else none
      else none) host := by
  intro begun hop packet
  rw [nativeOwedFrameDecision_frame]
  cases hop with
  | V4 octets => exact ⟨_, rfl, by simp [addrOf]⟩
  | V6 octets =>
    have six : (addrOf (.V6 octets)).length ≠ 4 := by simp [addrOf]
    obtain ⟨decoded, parse, header⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C packet)
    rw [← wire_eq] at header
    simp only [nativeOwedPacketHop6, parse, bind_ok, six, ↓reduceIte]
    cases decoded with
    | none =>
      have bad : ¬ (40 ≤ (wire packet.val).length ∧ v6Version (wire packet.val) = 6) := fun good =>
        header.elim (fun short => absurd short.1 (by omega)) fun wrong => wrong.2.2 good.2
      exact ⟨none, rfl, (ite_eq_right bad).symm⟩
    | some read =>
      obtain ⟨long, version, -, -, -, source, destination⟩ := header
      rw [← source, ← destination, U128.BitVec_ofNat_val, U128.BitVec_ofNat_val]
      simp only [long, version, and_self, ↓reduceIte, sendsRun, routed]
      by_cases special : read.source = 0#u128 ∧ read.destination = mld.ALL_MLDV2_ROUTERS
      · simp only [special, and_self, true_or, ↓reduceIte, bind_ok]
        cases begun
        · exact ⟨_, rfl, by simp only [Bool.false_eq_true, ↓reduceIte, Option.map_map, Function.comp_def, (addrOf_v6 _).2]⟩
        · exact ⟨_, rfl, rfl⟩
      · simp only [special, false_or, ↓reduceIte, bind_ok]
        cases sends read.source
        · exact ⟨none, rfl, rfl⟩
        cases begun
        · exact ⟨_, rfl, by simp only [Bool.false_eq_true, ↓reduceIte, Option.map_map, Function.comp_def, (addrOf_v6 _).2]⟩
        · exact ⟨_, rfl, rfl⟩

/-- The native recheck is `revalidate_frame6` where no static route is installed. -/
theorem revalidate_frame6_reads
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (laws : MemLaws mem)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (addresses : Slice Cidr6)
    (addressRead : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok addresses)
    (addressFits : host.v6_len.val ≤ addresses.length) (noStatic : host.routes6_len = 0#usize) (now : U64) :
    NativeOwedCheckReads mem .V6 now (revalidate_frame6 host.config.gateway6
      ⟨addresses.val.take host.v6_len.val, configuredCidrs host.six, duplicateCidrs host.six⟩) host :=
  recheck6_reads
    (fun source => by
      obtain ⟨held, run, rfl⟩ := ok_of_spec (holds6_spec mem host addresses addressRead addressFits source)
      exact IpLayerHost.sends_from6_noRoutes laws noStatic run)
    fun destination => by
      obtain ⟨hop, run, rfl⟩ := ok_of_spec (next_hop6_at_spec mem host addresses addressRead addressFits noStatic destination now)
      exact run

end IpLayerDropTo
