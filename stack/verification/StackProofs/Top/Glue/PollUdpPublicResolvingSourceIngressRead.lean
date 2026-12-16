import StackProofs.Top.Glue.PollUdpPublicResolvingSourceIngressTaken
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceIngressReadback
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryKept

/-! # Public `recv` and `recv_slice` on the public history

Every answer of both calls, at any stage: lookups active or not, a report owed or
not, named entries queued or not. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- What each answer of the native `recv` says of the returned sockets `us'`. -/
def PublicSourceRecv (udp : sockets.UdpMemory UM UE U P Rows Addr) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (history : PublicSourceHistory) (set : Socks) (handle : sockets.UdpHandle) (us' : UdpSocks) :
    core.result.Result (Slice U8 × sockets.udp.UdpTo) sockets.udp.UdpRecvError → Prop
  | .Ok (data, peer) => ∃ slot row back rx' m rest met, ∃ pay : Slice U8, data.val = udpReadOctets pay.val m ∧
      peer = udpReadPeer m ∧
      PublicSourceReceived udp c₀ facts₀ n history set us' handle slot row back rx' m rest met pay
  | .Err why => UdpNoHead udp set.udp handle why us' ∧
      UdpRowsExtEq udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp us'.udp ∧
      history.OnRows udp c₀ facts₀ n { set with udp := us' }

/-- The same for `recv_slice`, with the caller's buffer before and after.
`Truncated` writes nothing: the buffer, every row and the history stay, and the
handle finds the same datagram first. -/
def PublicSourceRecvSlice (udp : sockets.UdpMemory UM UE U P Rows Addr) (c₀ : Cfg) (facts₀ : Udp.Host.Facts)
    (n : Usize) (history : PublicSourceHistory) (set : Socks) (handle : sockets.UdpHandle) (out : Slice U8)
    (us' : UdpSocks) (out' : Slice U8) :
    core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError → Prop
  | .Ok (size, peer) => ∃ slot row back rx' m rest met, ∃ pay : Slice U8,
      size.val = (udpReadOctets pay.val m).length ∧ size.val ≤ out.length ∧
      out'.val = udpReadOctets pay.val m ++ out.val.drop size.val ∧ peer = udpReadPeer m ∧
      PublicSourceReceived udp c₀ facts₀ n history set us' handle slot row back rx' m rest met pay
  | .Err .Truncated => out' = out ∧ ∃ slot row back m rest met, ∃ pay : Slice U8, ∃ back',
      UdpHeadFound udp set.udp handle slot row back m rest met pay ∧
      out.length < (udpReadOctets pay.val m).length ∧ us' = udpRowPut set.udp back row ∧
      UdpHeadFound udp us' handle slot row back' m rest met pay ∧
      UdpRowsExtEq udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp us'.udp ∧
      history.OnRows udp c₀ facts₀ n { set with udp := us' }
  | .Err why => out' = out ∧ UdpNoHead udp set.udp handle why us' ∧
      UdpRowsExtEq udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp us'.udp ∧
      history.OnRows udp c₀ facts₀ n { set with udp := us' }

/-- A read that found nothing leaves every row as it was. -/
private theorem UdpNoHead.same_rows {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst) {us us' : UdpSocks}
    {handle : sockets.UdpHandle} {why : sockets.udp.UdpRecvError} (none_ : UdpNoHead udp us handle why us') :
    UdpRowsExtEq udp.fictionet_layer_udpmemoryMemoryInst us.udp us'.udp := by
  cases none_ with
  | stale | missing => exact .refl _ _
  | empty _ read access => exact .of_row_write_same storage.rows read access

theorem publicSource_recv_on_rows {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
    {n : Usize} {history : PublicSourceHistory} {set : Socks} {us' : UdpSocks} {handle : sockets.UdpHandle}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    {answer : core.result.Result (Slice U8 × sockets.udp.UdpTo) sockets.udp.UdpRecvError}
    (initial : history.OnRows udp c₀ facts₀ n set)
    (ran : sockets.udp_calls.UdpSockets.recv udp set.udp handle = ok (answer, us')) :
    PublicSourceRecv udp c₀ facts₀ n history set handle us' answer := by
  have native := native_udp_recv_of_run storage (initial.readable storage) ran
  cases answer with
  | Ok pair =>
    obtain ⟨slot, row, back, m, rest, met, pay, rx', head, popped, rfl, octets, peer⟩ := native
    exact ⟨slot, row, back, rx', m, rest, met, pay, octets, peer, initial.received storage head popped⟩
  | Err why =>
    have same_ := native.same_rows storage
    exact ⟨native, same_, initial.same_rows same_⟩

theorem publicSource_recv_slice_on_rows {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg}
    {facts₀ : Udp.Host.Facts} {n : Usize} {history : PublicSourceHistory} {set : Socks} {us' : UdpSocks}
    {handle : sockets.UdpHandle} (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    {out out' : Slice U8} {answer : core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError}
    (initial : history.OnRows udp c₀ facts₀ n set)
    (ran : sockets.udp_calls.UdpSockets.recv_slice udp set.udp handle out = ok (answer, us', out')) :
    PublicSourceRecvSlice udp c₀ facts₀ n history set handle out us' out' answer := by
  have native := native_udp_recv_slice_of_run storage (initial.readable storage) ran
  cases answer with
  | Ok pair =>
    obtain ⟨slot, row, back, m, rest, met, pay, rx', head, popped, rfl, size, room, octets, peer⟩ := native
    exact ⟨slot, row, back, rx', m, rest, met, pay, size, room, octets, peer, initial.received storage head popped⟩
  | Err why =>
    cases why with
    | Truncated =>
      obtain ⟨buffer, slot, row, back, m, rest, met, pay, head, long, rfl⟩ := native
      obtain ⟨back', again⟩ := head.kept storage
      have same_ := UdpRowsExtEq.of_row_write_same storage.rows head.read head.access
      exact ⟨buffer, slot, row, back, m, rest, met, pay, back', head, long, rfl, again, same_, initial.same_rows same_⟩
    | InvalidHandle | WouldBlock =>
      obtain ⟨buffer, none_⟩ := native
      have same_ := none_.same_rows storage
      exact ⟨buffer, none_, same_, initial.same_rows same_⟩

#print axioms publicSource_recv_on_rows
#print axioms publicSource_recv_slice_on_rows

end StackGlue.Poll
