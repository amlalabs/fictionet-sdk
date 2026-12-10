import FictionetLayerIp.Groups.cast6
import CallTime
import Library

/-! # IP's `arrive` (the `Takes` impl) on the link's notices

A notice of the link (an address report, link parameters, a neighbour
unreachable) is no packet: `arrive` answers `Done` to it
(`layers/ip/src/lib.rs`, `Takes::arrive`): it forgets the frames owed to
an unreachable neighbour, takes the link's parameters, and reads nothing of
an address report. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- A record the link hands IP that is not a packet. -/
def LinkNotice : fictionet_interface_packets.ToIp (Slice U8) → Prop
  | .Packet _ => False
  | _ => True

/-- **IP answers `Done` to each notice of the link.** -/
theorem arrive_notice_done (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    {x : fictionet_interface_packets.ToIp (Slice U8)} (notice : LinkNotice x)
    {a : fictionet_core.layer.Arrival (fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))) fictionet_interface_packets.Taken}
    {s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (h : Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      mem s now x = ok (a, s')) : a = .Done := by
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive at h
  rw [Machines.call_time_eq, Std.bind_ok] at h
  cases x with
  | Packet _ => exact absurd notice id
  | Address _ => exact (Library.ok_pair_inj h).1.symm
  | Unreachable u =>
    obtain ⟨s1, -, h⟩ := Library.bind_ok_inv h
    exact (Library.ok_pair_inj h).1.symm
  | Parameters p =>
    obtain ⟨h1, -, h⟩ := Library.bind_ok_inv h
    exact (Library.ok_pair_inj h).1.symm

end IpEffect
