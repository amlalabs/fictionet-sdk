import FictionetLayerIp.Groups.Host_kept_hop4
import IpLayer.Lemmas.Host.BroadcastHop4

/-! # The hop that the rest of a datagram keeps (`Host.kept_hop4`)

The hop it had, unless that is a router's address and a broadcast address now (`LinkBroadcastLegal`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerHost

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem kept_hop4_eq (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {s4 : Slice Cidr4} (read : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok s4)
    (fits : h.v4_len.val ≤ s4.length) (c : Config) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (octets : Std.Array U8 4#usize) (destination : U32) {k : PathKey} (four : k.ipv6 = false)
    (to_ : k.destination = natBytes 4 destination.val) :
    Host.kept_hop4 mem h (.V4 octets) destination =
      ok (if LinkBroadcastLegal (hostOf c (s4.val.take h.v4_len.val) e6 g4 g6) k (addrOf (.V4 octets))
        then some (.V4 octets) else none) := by
  obtain ⟨_, toAll, rfl⟩ := ok_of_spec (broadcast_hop4_spec mem h s4 read fits (core.num.U32.from_be_bytes octets))
  have same : (natBytes 4 (core.num.U32.from_be_bytes octets).val == natBytes 4 destination.val) =
      decide (core.num.U32.from_be_bytes octets = destination) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun is => UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) is), fun is => by rw [is]⟩
  unfold Host.kept_hop4 LinkBroadcastLegal linkBroadcastLegal
  rw [four, to_, show addrOf (.V4 octets) = _ from (u32_from_be_bytes_wire octets).symm, linkBroadcastHop_hostOf, same]
  simp only [lift, bind_ok, toAll]
  cases bcastHop4 _ (core.num.U32.from_be_bytes octets) <;> by_cases core.num.U32.from_be_bytes octets = destination <;> simp [*]

/-- It keeps the hop or none. -/
theorem kept_hop4_same {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {hop kept : fictionet_core.addresses.Address} {destination : U32}
    (ran : Host.kept_hop4 mem h hop destination = ok (some kept)) : kept = hop := by
  unfold Host.kept_hop4 at ran
  grind [Library.bind_eq_ok]

theorem kept_hop4_reads (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {a b : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (same : SameRouting a b) (hop : fictionet_core.addresses.Address) (destination : U32) :
    Host.kept_hop4 mem a hop destination = Host.kept_hop4 mem b hop destination := by
  unfold Host.kept_hop4
  simp only [broadcast_hop4_reads mem same]

end IpLayerHost
