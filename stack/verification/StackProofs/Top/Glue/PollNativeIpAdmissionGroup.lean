import StackProofs.Top.Glue.PollNativeIpAdmissionTaken4
import StackProofs.Top.Glue.PollNativeIpAdmissionTaken6
import IpLayer.Lemmas.Queue.SlotPush
import IpLayer.Lemmas.V4.Base.V4IcmpWriteOk
import IpLayer.Top.Multicast.IgmpPacketRead
import IpLayer.Top.Multicast.MldPacketRead

/-! The group reports: an IGMPv2 Report and Leave from the host's first address or the
unspecified one, an MLDv2 Report from a link-local address or the unspecified one. Each
call makes at most one message, which the host's own check keeps. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {view : IpAdmissionView}

/-- The part the three emit calls share: a place is asked for, the packet written into it
and counted. -/
private def emitted (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (write : Slice U8 → Result (Option Usize × Slice U8)) (address : Result fictionet_core.addresses.Address) :
    Result (Bool × Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) := do
  let (o, slot_back) ← icmp.Icmp.slot mem host.icmp
  match o with
  | none => ok (false, { host with icmp := slot_back none })
  | some place =>
    let (o1, place1) ← write place
    match o1 with
    | none => ok (false, { host with icmp := slot_back (some place1) })
    | some len =>
      let a ← address
      let i1 ← icmp.Icmp.push mem (slot_back (some place1)) len a
      ok (true, { host with icmp := i1 })

/-- The source of an IGMP message: the first address, or the unspecified one. -/
private theorem igmp_source (reads : IpAdmissionReads mem host view) {source : U32}
    (run : (if host.v4_len > 0#usize then do
        let s ← mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4
        let c ← Slice.index_usize s 0#usize
        ok c.address
      else ok 0#u32) = ok source) : source = 0#u32 ∨ view.holds4 source = true := by
  split at run
  · rename_i some_
    obtain ⟨_, read, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, found, run⟩ := Library.bind_ok_inv run
    rw [← Library.ok_inj run]
    exact .inr (reads.holds4_of_place read some_ found)
  · exact .inl (Library.ok_inj run).symm

private theorem mld_source (reads : IpAdmissionReads mem host view) {slice : Slice Cidr6}
    (read : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok slice) {source : U128} :
    ∀ (fuel : Nat) (cursor : Usize), host.v6_len.val - cursor.val ≤ fuel →
      Host.mld_report_source_loop host.v6_len slice cursor = ok source →
      source = 0#u128 ∨ view.holds6 source = true := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro cursor enough run
    rw [Host.mld_report_source_loop.eq_def] at run
    split at run
    · rename_i active
      obtain ⟨_, found, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · rw [← Library.ok_inj run]
        exact .inr (reads.holds6_of_place read active found)
      · obtain ⟨next, stepped, run⟩ := Library.bind_ok_inv run
        have less : host.v6_len.val - next.val < host.v6_len.val - cursor.val := by
          have below : cursor.val < host.v6_len.val := active
          have sum := UScalar.add_equiv cursor 1#usize
          rw [stepped] at sum
          have one : (1#usize : Usize).val = 1 := rfl
          have := sum.2.1
          omega
        exact ih _ (Nat.lt_of_lt_of_le less enough) next (Nat.le_refl _) run
    · exact .inl (Library.ok_inj run).symm

end StackGlue.Poll
