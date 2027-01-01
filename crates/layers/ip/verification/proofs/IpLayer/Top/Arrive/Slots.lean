import IpLayer.Top.Rfc.NoticeAddress

/-! # The reassembly slots over one arrival -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- Every slot in use after the call was in use before it, for the same datagram and with the same
first time, timeout and deadline, or the call opened it: its timeout is the setting for IPv4 and 60
seconds for IPv6, its deadline is that long after its first time, and its first time is between IP's
clock before the call and after it. -/
theorem arrive_slots {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (laws : MemLaws mem)
    {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {below : fictionet_interface_packets.ToIp (Slice U8)} {a}
    {table : Slice reasm.Slot} {i : Nat} {slot : reasm.Slot}
    (run : (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused
      mem).arrive ip now below = ok (a, ip')) :
    mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref ip'.reasm.slots = ok table →
    table.val[i]? = some slot → slot.phase ≠ .Free →
    (∃ before old, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref ip.reasm.slots = ok before ∧
        before.val[i]? = some old ∧ old.phase ≠ .Free ∧ slot.key = old.key ∧
        slot.first = old.first ∧ slot.timeout_ms = old.timeout_ms ∧ slot.deadline = old.deadline) ∨
      (slot.timeout_ms = (match slot.key.version with
          | .V4 => ip.host.config.reassembly_timeout_ms
          | .V6 => 60000#u64) ∧
        slot.deadline.val = min (slot.first.val + slot.timeout_ms.val) U64.max ∧
        ip.host.now.val ≤ slot.first.val ∧ slot.first.val ≤ ip'.host.now.val) := by
  intro read get used
  rcases (IpLayerMoves.ip_arrive_moves laws run).1.moves.slots i slot ⟨table, read, get⟩ used with
    ⟨old, ⟨before, was, had⟩, busy, same⟩ | ⟨opened, -⟩
  · exact .inl ⟨before, old, was, had, busy, same.key, same.first, same.timeout, same.deadline⟩
  · refine .inr ⟨?_, opened.deadline, opened.after, opened.before⟩
    rw [opened.timeout]; cases slot.key.version <;> rfl

end IpLayerTop
