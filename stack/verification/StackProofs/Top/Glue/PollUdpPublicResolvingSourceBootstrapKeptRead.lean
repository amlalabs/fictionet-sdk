import StackProofs.Top.Glue.PollPublicUdpLifecycleStorage
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapPlain
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapKeptReadNative

/-! # recv and recv_slice

They write receive queues only, so every record and every send queue stays. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerRfc UdpQueue Machines.Storage
open StackEffect.StorageSliceVec UdpEffect

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
variable {n : Usize} {entries : List BootstrapUdpTracked}
variable {UE : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
  {before after : sockets.udp.UdpSockets UM UE U P Rows Addr} {handle : sockets.UdpHandle}

private theorem rx_written (storage : UdpStorageLaws (udpMemOf udp))
    (table : BootstrapUdpTable (udpMemOf udp) n before.udp entries) (plain : UdpTxPlain (udpMemOf udp) before.udp)
    (wrote : UdpRxWritten udp before after) :
    BootstrapUdpTable (udpMemOf udp) n after.udp entries ∧ UdpTxPlain (udpMemOf udp) after.udp := by
  cases wrote with
  | nothing => exact ⟨table, plain⟩
  | row rx access => exact bootstrapUdp_rx_written storage.rows table plain access rx

theorem bootstrapUdp_recv (storage : UdpStorageLaws (udpMemOf udp))
    (table : BootstrapUdpTable (udpMemOf udp) n before.udp entries) (plain : UdpTxPlain (udpMemOf udp) before.udp)
    {answer : core.result.Result (Slice U8 × sockets.udp.UdpTo) sockets.udp.UdpRecvError}
    (run : sockets.udp_calls.UdpSockets.recv udp before handle = ok (answer, after)) :
    BootstrapUdpTable (udpMemOf udp) n after.udp entries ∧ UdpTxPlain (udpMemOf udp) after.udp := by
  exact rx_written storage table plain (udpSockets_recv_written storage.rows run)

theorem bootstrapUdp_recv_slice (storage : UdpStorageLaws (udpMemOf udp))
    (table : BootstrapUdpTable (udpMemOf udp) n before.udp entries) (plain : UdpTxPlain (udpMemOf udp) before.udp)
    {out out' : Slice U8} {answer : core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError}
    (run : sockets.udp_calls.UdpSockets.recv_slice udp before handle out = ok (answer, after, out')) :
    BootstrapUdpTable (udpMemOf udp) n after.udp entries ∧ UdpTxPlain (udpMemOf udp) after.udp := by
  exact rx_written storage table plain (udpSockets_recv_slice_written storage.rows run)

end StackGlue.Poll
