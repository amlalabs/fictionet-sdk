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

/-- A buffer shorter than the head gets `Truncated`, with the set and the
buffer as they were. The same datagram is still first, and a later buffer that
holds it reads it whole. -/
theorem owned_udp_recv_truncated_then_observed (ss : AppVecSockets) (h : sockets.UdpHandle) (idx : Usize)
    (row : Row) (m : Meta) (rest : List Meta) (met : Slice Meta) (pay out later : Slice U8)
    (handle : sockets.udp.UdpSockets.row_of (vecUdpSocketsMemory .Off) ss.udp h = ok (.Ok idx))
    (rowRead : ss.udp.udp.rows.slice.val[idx.val]? = some row)
    (view : UdpQueue.View metaRead payloadRead row.rx (m :: rest) met pay)
    (optionless : ∃ src check, m.entry = .Datagram src check 0#usize)
    (short : out.length < (UdpQueue.octetsOf pay.val m).length)
    (fits : (UdpQueue.octetsOf pay.val m).length ≤ later.length) :
    ownedUdpRecv ss h out = ok (.Err .Truncated, ss, out) ∧
    OwnedUdpReceiveObserved ss h later ⟨⟨m.remote, m.port⟩, some m.local⟩ (UdpQueue.octetsOf pay.val m) :=
  ⟨receive_owned ss h out _ _ _
      (owned_udp_recv_slice_truncated ss.udp h idx row m rest met pay out handle rowRead view optionless short),
    owned_udp_recv_observed ss h idx row m rest met pay later handle rowRead view optionless
      (List.ne_nil_of_length_pos (Nat.zero_lt_of_lt short)) fits⟩

/-- Empty receive queues admit no successful nonempty receive observation,
even when the handle resolves to a valid row. -/
theorem owned_udp_empty_no_observation (ss : AppVecSockets) (h : sockets.UdpHandle) (idx : Usize)
    (row : Row) (out : Slice U8) (dest : sockets.udp.UdpTo) (bytes : List U8)
    (handle : sockets.udp.UdpSockets.row_of (vecUdpSocketsMemory .Off) ss.udp h = ok (.Ok idx))
    (read : ss.udp.udp.rows.slice.val[idx.val]? = some row) (empty : row.rx.len = 0#usize) :
    ¬ OwnedUdpReceiveObserved ss h out dest bytes := by
  intro observation
  obtain ⟨_, _, _, _, success, _, _⟩ := observation
  rw [owned_udp_recv_empty ss h idx row out handle read empty] at success
  cases congrArg Prod.fst (Result.ok_injective success)

/-- A socket pair with a nonempty datagram on its receiving row and no
datagram on its other row gives the requested observation only on the
receiving handle. The readbacks identify the two actual receive queues. -/
theorem owned_udp_recv_pair_observed {ss : AppVecSockets} {receiver other : sockets.UdpHandle}
    {recvIdx otherIdx : Usize} {recvRow otherRow : Row}
    (m : Meta) (rest : List Meta) (met : Slice Meta) (pay out : Slice U8)
    (recvHandle : sockets.udp.UdpSockets.row_of (vecUdpSocketsMemory .Off) ss.udp receiver = ok (.Ok recvIdx))
    (otherHandle : sockets.udp.UdpSockets.row_of (vecUdpSocketsMemory .Off) ss.udp other = ok (.Ok otherIdx))
    (recvRead : ss.udp.udp.rows.slice.val[recvIdx.val]? = some recvRow)
    (otherRead : ss.udp.udp.rows.slice.val[otherIdx.val]? = some otherRow)
    (view : UdpQueue.View metaRead payloadRead recvRow.rx (m :: rest) met pay)
    (optionless : ∃ src check, m.entry = .Datagram src check 0#usize)
    (nonempty : UdpQueue.octetsOf pay.val m ≠ [])
    (fits : (UdpQueue.octetsOf pay.val m).length ≤ out.length)
    (otherEmpty : otherRow.rx.len = 0#usize) :
    OwnedUdpReceiveObserved ss receiver out ⟨⟨m.remote, m.port⟩, some m.local⟩
      (UdpQueue.octetsOf pay.val m) ∧
    ¬ OwnedUdpReceiveObserved ss other out ⟨⟨m.remote, m.port⟩, some m.local⟩
      (UdpQueue.octetsOf pay.val m) :=
  ⟨owned_udp_recv_observed ss receiver recvIdx recvRow m rest met pay out recvHandle recvRead
      view optionless nonempty fits,
    owned_udp_empty_no_observation ss other otherIdx otherRow out _ _ otherHandle otherRead otherEmpty⟩

/-- Omitting the interface poll from the constructor-to-send sequence
leaves both receive queues empty. Neither handle can observe the datagram. -/
theorem standard_owned_udp_send_without_poll {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {mtu : U32} {ss s₁ s₂ : AppVecSockets} {a b : sockets.UdpHandle}
    (start : StandardOwnedSocketStart id tcpKey udpKey mtu ss)
    (pair : StandardOwnedUdpPair ss s₁ s₂ a b)
    (portA portB : U16) (nonzeroA : portA ≠ 0#u16) (nonzeroB : portB ≠ 0#u16)
    (differentPorts : portA ≠ portB)
    (ip src : Array U8 4#usize) (remoteValid : core.num.U32.from_be_bytes ip ≠ 0#u32)
    (data out : Slice U8) (nonempty : 0 < data.length) (fits : data.length ≤ 1452) :
    ∃ s₃ s₄ s₅,
      ownedUdpBind s₂ a portA = ok (.Ok (), s₃) ∧
      ownedUdpBind s₃ b portB = ok (.Ok (), s₄) ∧
      (∀ (RS MS : Std.Usize) (i : iface.InterfaceOf RS MS), i.stack.ip.host.v4_len.val ≤ 4 →
        UdpSourceFor i.stack (.V4 ip) (some (.V4 src)) → data.length ≤ (udpLimits i.stack).1.val →
        ownedUdpSend s₄ i a data ⟨⟨.V4 ip, portB⟩, none⟩ = ok (.Ok (), s₅)) ∧
      ownedUdpRecv s₅ a out = ok (.Err .WouldBlock, s₅, out) ∧
      ownedUdpRecv s₅ b out = ok (.Err .WouldBlock, s₅, out) ∧
      ∀ dest, ¬ OwnedUdpReceiveObserved s₅ b out dest data.val := by
  obtain ⟨s₃, s₄, s₅, rowA, rowB, _, _, _, _, bindA, bindB, sent, rows,
    _, _, _, _, _, _, _, _, _, _, emptyA, emptyB, _, _, lookupA, lookupB, _, _, _, _, _, _, _, _⟩ :=
    standard_owned_udp_pair_send start pair portA portB nonzeroA nonzeroB differentPorts
      ip src remoteValid data nonempty fits
  have readA : s₅.udp.udp.rows.slice.val[(0#usize : Usize).val]? = some rowA := by rw [rows]; rfl
  have readB : s₅.udp.udp.rows.slice.val[(1#usize : Usize).val]? = some rowB := by rw [rows]; rfl
  exact ⟨s₃, s₄, s₅, bindA, bindB, sent,
    owned_udp_recv_empty s₅ a 0#usize rowA out lookupA readA emptyA,
    owned_udp_recv_empty s₅ b 1#usize rowB out lookupB readB emptyB,
    fun dest => owned_udp_empty_no_observation s₅ b 1#usize rowB out dest data.val lookupB readB emptyB⟩

#print axioms ownedUdpRecv
#print axioms OwnedUdpReceiveObserved
#print axioms owned_udp_recv_empty
#print axioms owned_udp_recv_consumes
#print axioms owned_udp_recv_observed
#print axioms owned_udp_recv_truncated_then_observed
#print axioms owned_udp_empty_no_observation
#print axioms owned_udp_recv_pair_observed
#print axioms standard_owned_udp_send_without_poll

end StackGlue.Poll
