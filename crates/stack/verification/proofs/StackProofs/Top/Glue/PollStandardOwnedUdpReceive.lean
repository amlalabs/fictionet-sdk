import StackProofs.Top.Glue.PollOwnedUdpNativeRecv
import StackProofs.Top.Glue.PollStandardOwnedUdpSend

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev udpMemory := vecUdpSocketsMemory .Off
private abbrev mem := vecUdpMemory .Off
private abbrev Row := Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8)
private abbrev OwnedUdp := sockets.udp.UdpSockets Unit (alloc.vec.Vec sockets.UdpEntry)
  (alloc.vec.Vec Meta) (alloc.vec.Vec U8) (alloc.vec.Vec Row) UdpAddresses
private abbrev metaRead := mem.coreconvertAsRefSelf_MetaSliceMetaInst
private abbrev payloadRead := mem.coreconvertAsRefSelf_PayloadSliceU8Inst

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

/-- Read using the owned socket set's public UDP accessor and `recv_slice`. -/
def ownedUdpRecv (ss : AppVecSockets) (h : sockets.UdpHandle) (out : Slice U8) :
    Result (core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError ×
      AppVecSockets × Slice U8) := do
  let (udp, put) ← sockets.SocketSet.udp_mut vecTcpSocketsMemory (vecUdpSocketsMemory .Off) ss
  let (answer, next, bytes) ← sockets.udp_calls.UdpSockets.recv_slice (vecUdpSocketsMemory .Off) udp h out
  ok (answer, put next, bytes)

private theorem receive_owned (ss : AppVecSockets) (h : sockets.UdpHandle) (out : Slice U8)
    (answer : core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError)
    (next : OwnedUdp) (bytes : Slice U8)
    (run : sockets.udp_calls.UdpSockets.recv_slice udpMemory ss.udp h out = ok (answer, next, bytes)) :
    ownedUdpRecv ss h out = ok (answer, { ss with udp := next }, bytes) := by
  unfold ownedUdpRecv
  exact thenOk (a := (ss.udp, fun udp => { ss with udp })) rfl (thenOk run rfl)

/-- A valid handle on an empty receive queue returns `WouldBlock` and the
same socket set and output buffer. -/
theorem owned_udp_recv_empty (ss : AppVecSockets) (h : sockets.UdpHandle) (idx : Usize)
    (row : Row) (out : Slice U8)
    (handle : sockets.udp.UdpSockets.row_of (vecUdpSocketsMemory .Off) ss.udp h = ok (.Ok idx))
    (read : ss.udp.udp.rows.slice.val[idx.val]? = some row) (empty : row.rx.len = 0#usize) :
    ownedUdpRecv ss h out = ok (.Err .WouldBlock, ss, out) :=
  receive_owned ss h out _ _ _ (owned_udp_recv_slice_empty ss.udp h idx row out handle read empty)

/-- A read that fits copies the head and consumes it: the returned set differs
from the old one in that row's receive queue only, which holds the rest. -/
theorem owned_udp_recv_consumes (ss : AppVecSockets) (h : sockets.UdpHandle) (idx : Usize)
    (row : Row) (m : Meta) (rest : List Meta) (met : Slice Meta) (pay out : Slice U8)
    (handle : sockets.udp.UdpSockets.row_of (vecUdpSocketsMemory .Off) ss.udp h = ok (.Ok idx))
    (rowRead : ss.udp.udp.rows.slice.val[idx.val]? = some row)
    (view : UdpQueue.View metaRead payloadRead row.rx (m :: rest) met pay)
    (optionless : ∃ src check, m.entry = .Datagram src check 0#usize)
    (fits : (UdpQueue.octetsOf pay.val m).length ≤ out.length) :
    ∃ (count : Usize) (q : Queue (alloc.vec.Vec Meta) (alloc.vec.Vec U8)) (buf : Slice U8),
      ownedUdpRecv ss h out = ok (.Ok (count, ⟨⟨m.remote, m.port⟩, some m.local⟩),
        { ss with udp := ownedUdpSetRow ss.udp idx { row with rx := q } }, buf) ∧
      count.val = (UdpQueue.octetsOf pay.val m).length ∧
      buf.val = UdpQueue.octetsOf pay.val m ++ out.val.drop count.val ∧
      UdpQueue.View metaRead payloadRead q rest met pay := by
  obtain ⟨count, q, buf, run, length, bytes, _, kept⟩ :=
    owned_udp_recv_slice_fits ss.udp h idx row m rest met pay out handle rowRead view optionless fits
  exact ⟨count, q, buf, receive_owned ss h out _ _ _ run, length, bytes, kept⟩

/-- A receive observation records success on the selected handle, the actual
local and remote endpoints, and the exact nonempty prefix returned to the caller. -/
def OwnedUdpReceiveObserved (ss : AppVecSockets) (h : sockets.UdpHandle) (out : Slice U8)
    (dest : sockets.udp.UdpTo) (bytes : List U8) : Prop :=
  bytes ≠ [] ∧
  ∃ (count : Usize) (next : AppVecSockets) (buf : Slice U8),
    ownedUdpRecv ss h out = ok (.Ok (count, dest), next, buf) ∧
    count.val = bytes.length ∧ buf.val.take count.val = bytes

/-- An optionless datagram at a resolved socket's receive head can be read
through `recv_slice`, including its actual endpoints and exact payload. -/
theorem owned_udp_recv_observed (ss : AppVecSockets) (h : sockets.UdpHandle) (idx : Usize)
    (row : Row) (m : Meta) (rest : List Meta) (met : Slice Meta) (pay out : Slice U8)
    (handle : sockets.udp.UdpSockets.row_of (vecUdpSocketsMemory .Off) ss.udp h = ok (.Ok idx))
    (rowRead : ss.udp.udp.rows.slice.val[idx.val]? = some row)
    (view : UdpQueue.View metaRead payloadRead row.rx (m :: rest) met pay)
    (optionless : ∃ src check, m.entry = .Datagram src check 0#usize)
    (nonempty : UdpQueue.octetsOf pay.val m ≠ [])
    (fits : (UdpQueue.octetsOf pay.val m).length ≤ out.length) :
    OwnedUdpReceiveObserved ss h out ⟨⟨m.remote, m.port⟩, some m.local⟩ (UdpQueue.octetsOf pay.val m) := by
  obtain ⟨count, q, buf, run, length, bytes, _⟩ :=
    owned_udp_recv_consumes ss h idx row m rest met pay out handle rowRead view optionless fits
  exact ⟨nonempty, count, _, buf, run, length, by rw [bytes, length, List.take_left' rfl]⟩

#print axioms ownedUdpRecv
#print axioms OwnedUdpReceiveObserved
#print axioms owned_udp_recv_empty
#print axioms owned_udp_recv_consumes
#print axioms owned_udp_recv_observed
end StackGlue.Poll
