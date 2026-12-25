import IpLayer.Top.Rfc.NoticeAddress

/-! # A packet does not change IP's IPv6 table or gateway -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- A packet leaves the IPv6 gateway and the IPv6 table as they were: only the link's reports change
them. `arrive_settings` says what else stays. -/
theorem arrive_packet {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (laws : MemLaws mem)
    {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {packet : fictionet_interface_packets.IpInput (Slice U8)} {a}
    (run : (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
      mem).arrive ip now (.Packet packet) = ok (a, ip')) :
    ip'.host.config.gateway6 = ip.host.config.gateway6 ∧ ip'.host.six = ip.host.six := by
  obtain ⟨config, six⟩ := (IpLayerMoves.ip_arrive_moves (below := .Packet packet) (out := (a, ip')) laws run).2.kept
  exact ⟨congrArg (·.gateway6) config, six⟩

end IpLayerTop
