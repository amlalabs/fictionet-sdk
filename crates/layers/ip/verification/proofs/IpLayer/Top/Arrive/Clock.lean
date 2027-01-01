import IpLayer.Top.Rfc.NoticeAddress

/-! # IP's clock over one arrival -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The clock never runs back, and it never passes the later of itself and the time of the call.
A time of `u64::MAX` counts as the millisecond before it. -/
theorem arrive_clock {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (laws : MemLaws mem)
    {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {below : fictionet_interface_packets.ToIp (Slice U8)} {a}
    (run : (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused
      mem).arrive ip now below = ok (a, ip')) :
    ip.host.now.val ≤ ip'.host.now.val ∧
      ip'.host.now.val ≤ max ip.host.now.val (min now.val (U64.max - 1)) := by
  have moves := (IpLayerMoves.ip_arrive_moves laws run).1.moves.host
  exact ⟨moves.clock, by have := moves.late; rw [Machines.callNow_val] at this; exact this⟩

end IpLayerTop
