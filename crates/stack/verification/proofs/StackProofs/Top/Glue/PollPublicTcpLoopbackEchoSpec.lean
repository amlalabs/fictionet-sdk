import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoAnchor
import TcpLayer.Effect.Output.TextUntimed

/-! # Parts of the TCP echo on the bare-IP loopback

The SENDs that carry `b"hello\n"` and the bare ACK, taking a frame at the peer, and that names read the same in a table
with the same entries. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv TcpLayerTopDataRing

set_option autoImplicit false

namespace StackGlue.Poll

local notation:max "wireBytes" l:max => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-- Concrete IPv4 send request metadata for a 26-byte TCP data segment
(`192.0.2.1 -> 192.0.2.1`, protocol `6`, `DF = Want`). -/
def loopbackData26IpSend : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading :=
  { source := .V4 loopbackIpv4Octets
    destination := .V4 loopbackIpv4Octets
    protocol := 6#u8
    tos := 0#u8
    hop_limit := none
    df_mode := .Want
    options := .NONE
    payload := 26#u32
    receiver_limit := none
    initializing := false }

/-- Concrete IPv4 send request metadata for a 20-byte header-only TCP segment
(pure ACK or FIN+ACK, `192.0.2.1 -> 192.0.2.1`, protocol `6`, `DF = Want`). -/
def loopbackHdr20IpSend : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading :=
  { source := .V4 loopbackIpv4Octets
    destination := .V4 loopbackIpv4Octets
    protocol := 6#u8
    tos := 0#u8
    hop_limit := none
    df_mode := .Want
    options := .NONE
    payload := 20#u32
    receiver_limit := none
    initializing := false }

theorem loopback_take_from_frame (frame : Slice U8) (d : FictionetSpec.Ip.Ipv4Datagram)
    (segBytes : List UInt8)
    (hEnc : FictionetSpec.Ip.Ipv4Encodes d (wireBytes frame.val))
    (hIhl : d.header.ihl.toNat = 5) (hPay : d.payload = segBytes)
    (seg : Slice U8) (hVal : seg.val = frame.val.drop 20) :
    TcpSegmentRfc.tb seg.val = segBytes := by
  rw [hVal, ipv4_encodes_drop20_eq_payload frame d hEnc hIhl, hPay]

theorem row_of_of_same_entries {ts ts' : sockets.tcp.TcpSockets Unit
    (alloc.vec.Vec sockets.TcpEntry) (alloc.vec.Vec U8)
    (alloc.vec.Vec fictionet_layer_tcp.assemble.Run) (alloc.vec.Vec LoopbackTcpRow)
    (alloc.vec.Vec fictionet_layer_tcp.Owed)}
    {h : sockets.TcpHandle} {r : core.result.Result Usize Unit}
    (hEnt : ts'.entries = ts.entries)
    (hRow : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ts h = ok r) :
    sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ts' h = ok r := by
  unfold sockets.tcp.TcpSockets.row_of at hRow ⊢; rw [hEnt]; exact hRow

theorem recv_name_of_same_entries {ts ts' : sockets.tcp.TcpSockets Unit
    (alloc.vec.Vec sockets.TcpEntry) (alloc.vec.Vec U8)
    (alloc.vec.Vec fictionet_layer_tcp.assemble.Run) (alloc.vec.Vec LoopbackTcpRow)
    (alloc.vec.Vec fictionet_layer_tcp.Owed)}
    {at_ : Usize} {r : core.result.Result fictionet_interface_streams.tcp.TcpName sockets.tcp.RecvError}
    (hEnt : ts'.entries = ts.entries)
    (hNm : sockets.tcp_data.TcpSockets.recv_name vecTcpSocketsMemory ts at_ = ok r) :
    sockets.tcp_data.TcpSockets.recv_name vecTcpSocketsMemory ts' at_ = ok r := by
  unfold sockets.tcp_data.TcpSockets.recv_name sockets.tcp.TcpSockets.name_at at hNm ⊢; rw [hEnt]; exact hNm

end StackGlue.Poll
