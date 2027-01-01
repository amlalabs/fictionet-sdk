import IpLayer.Top.Rfc.NoticeAddress

/-! # The IPv6 route IP remembers, over one arrival -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The route of the last IPv6 destination, with the time it ends, is as it was, or both are cleared. -/
theorem arrive_last_route6 {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (laws : MemLaws mem)
    {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {below : fictionet_interface_packets.ToIp (Slice U8)} {a}
    (run : (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused
      mem).arrive ip now below = ok (a, ip')) :
    (ip'.host.last6 = ip.host.last6 ∧ ip'.host.last6_until = ip.host.last6_until) ∨
      (ip'.host.last6 = (0#u128, 0#u128, none) ∧ ip'.host.last6_until = core.num.U64.MAX) := by
  exact (IpLayerMoves.ip_arrive_moves laws run).1.moves.host.last6

end IpLayerTop
