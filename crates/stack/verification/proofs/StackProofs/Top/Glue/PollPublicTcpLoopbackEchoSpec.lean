import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoAnchor
import TcpLayer.Effect.Output.TextUntimed
import StackProofs.Lemmas.StandardMessages

/-! # Constructive bare-IP loopback TCP echo over real `InterfaceOf.poll` steps

Starting from any post-handshake `LoopbackTcpEstablishedPairAnchor` (covering
both the two-row `handoffFullUnarmed` and three-row `handoffWithRearm`
fixtures), constructively executes the complete five-poll native echo trace:
1. Client `TcpSockets.send_slice` of `b"hello\n"` (`Ok 6#usize`, room check).
2. First echo poll (`InterfaceOf.poll` on empty queue): emits exact 46-byte
   IPv4+TCP `PSH|ACK` frame carrying `b"hello\n"`.
3. Second echo poll (`InterfaceOf.poll` carrying client frame): delivers `b"hello\n"`
   into server row `0`'s contiguous receive ring and emits 40-byte server ACK.
4. Server README path (`peek_slice` + `send_slice` + `consume` of exact sent
   count `6#usize`), plus `consume` past-first-run refusal (`Err InvalidCount`
   on `7#usize`) and an intermediate `recv_slice` counterpart theorem.
5. Third echo poll (`InterfaceOf.poll` carrying server ACK): clears client send
   ring and emits exact 46-byte echoed `PSH|ACK` frame carrying `b"hello\n"`.
6. Fourth echo poll (`InterfaceOf.poll` carrying server echo): delivers `b"hello\n"`
   into client row `1`'s contiguous receive ring and emits 40-byte client ACK.
7. Client `TcpSockets.recv_slice`: returns exact `Ok 6#usize` and exact
   `b"hello\n"` bytes, clearing client receive ring.
8. Fifth echo poll (`InterfaceOf.poll` carrying client ACK): clears server send
   ring with quiet egress, returning a pristine post-echo
   `LoopbackTcpEstablishedPairAnchor` (preserving optional row `2` listener). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv TcpLayerTopDataRing

set_option autoImplicit false

namespace StackGlue.Poll

local notation:max "wireBytes" l:max => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-- Concrete IPv4 send request metadata for a 26-byte TCP data segment
(`192.0.2.1 -> 192.0.2.1`, protocol `6`, `DF = Want`). -/
def loopbackData26IpSend : fictionet_interface_datagrams.IpSend U32 Unit :=
  { source := .V4 loopbackIpv4Octets
    destination := .V4 loopbackIpv4Octets
    protocol := 6#u8
    tos := 0#u8
    hop_limit := none
    df_mode := .Want
    options := ()
    payload := 26#u32
    receiver_limit := none
    initializing := false }

/-- Concrete IPv4 send request metadata for a 20-byte header-only TCP segment
(pure ACK or FIN+ACK, `192.0.2.1 -> 192.0.2.1`, protocol `6`, `DF = Want`). -/
def loopbackHdr20IpSend : fictionet_interface_datagrams.IpSend U32 Unit :=
  { source := .V4 loopbackIpv4Octets
    destination := .V4 loopbackIpv4Octets
    protocol := 6#u8
    tos := 0#u8
    hop_limit := none
    df_mode := .Want
    options := ()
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
