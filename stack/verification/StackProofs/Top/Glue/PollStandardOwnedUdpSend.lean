import StackProofs.Top.Glue.UdpSendSliceCall
import StackProofs.Top.Glue.PollRowsWriteBack
import StackProofs.Top.Glue.PollStandardOwnedUdpBind
import StackProofs.Top.Glue.UdpSendChosen
import UdpLayer.Lemmas.Queue

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev udpMemory := vecUdpSocketsMemory .Off
private abbrev TxQueue := Queue (alloc.vec.Vec Meta) (alloc.vec.Vec U8)
private abbrev Row := Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8)
private abbrev OwnedUdp := sockets.udp.UdpSockets Unit (alloc.vec.Vec sockets.UdpEntry)
    (alloc.vec.Vec Meta) (alloc.vec.Vec U8) (alloc.vec.Vec Row) UdpAddresses
private abbrev mem := vecUdpMemory .Off
private abbrev metaRead := mem.coreconvertAsRefSelf_MetaSliceMetaInst
private abbrev metaWrite := mem.coreconvertAsMutSelf_MetaSliceMetaInst
private abbrev payloadRead := mem.coreconvertAsRefSelf_PayloadSliceU8Inst
private abbrev payloadWrite := mem.coreconvertAsMutSelf_PayloadSliceU8Inst

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

theorem owned_udp_empty_queue_view (q : TxQueue) (len : q.len = 0#usize)
    (start : q.start = 0#usize) (tail : q.tail = 0#usize)
    (metaSize : q.meta.slice.length = 2) (payloadSize : q.payload.slice.length = 1452) :
    UdpQueue.View metaRead payloadRead q [] q.meta.slice q.payload.slice := by
  have zero : q.len.val = 0 := by rw [len]; rfl
  refine ⟨rfl, rfl, by omega, zero, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [start, metaSize]
    decide
  · intro k range
    simp at range
  · rw [tail]
    rfl
  · rw [payloadSize]
    scalar_tac
  · rw [metaSize]
    scalar_tac

private theorem push_nonempty (q : TxQueue)
    (v : UdpQueue.View metaRead payloadRead q [] q.meta.slice q.payload.slice)
    (payloadSize : q.payload.slice.length = 1452)
    (src : Array U8 4#usize) (dest : addresses.Address) (port : U16) (outbound : Entry)
    (data : Slice U8) (fits : data.length ≤ 1452) :
    ∃ q' at' waited meta' pay',
      Queue.push metaRead metaWrite payloadRead payloadWrite q (.V4 src) dest port outbound data =
        ok (true, q') ∧
      UdpLayerTop.Joined metaRead payloadRead q' [] q.payload.slice (.V4 src) dest port outbound
        (Slice.len data) data.val at' waited meta' pay' := by
  obtain ⟨okPush, q', runRan, run⟩ := UdpLayerTop.push_joins metaRead metaWrite payloadRead payloadWrite
    (vecUdpLayerRfcLawfulMeta .Off) (vecUdpLayerRfcLawfulPayload .Off)
    v (.V4 src) dest port outbound data
  have success : okPush = true := by
    cases okPush
    · rcases (run.refused rfl).2 with impossible | tooLarge
      · exact (impossible rfl).elim
      · rw [UdpLayerRfc.slice_len_val] at tooLarge
        omega
    · rfl
  obtain ⟨at', waited, meta', pay', result⟩ := run.joined success
  exact ⟨q', at', waited, meta', pay', success ▸ runRan, result⟩

private theorem mutable_row (s : OwnedUdp) (row : Row)
    (read : s.udp.rows.slice.val[0]? = some row) :
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.udp.rows 0#usize =
      ok (some row, fun next => alloc.vec.Vec.mk (s.udp.rows.slice.set_opt 0#usize next)) := by
  change layer.Rows.Blanket.row_mut (alloc.vec.Vec.Insts.CoreConvertAsRefSlice Row)
    (alloc.vec.Vec.Insts.CoreConvertAsMutSlice Row) s.udp.rows 0#usize = _
  unfold layer.Rows.Blanket.row_mut
  apply thenOk (a := (s.udp.rows.slice, alloc.vec.Vec.mk)) rfl
  have get : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Row)
      s.udp.rows.slice 0#usize = ok (some row, fun next => s.udp.rows.slice.set_opt 0#usize next) := by
    unfold core.slice.Slice.get_mut
    rw [← read]
    rfl
  exact thenOk get rfl

private def afterSend (s : OwnedUdp) (row : Row) (entry : sockets.UdpEntry) (q : TxQueue) : OwnedUdp :=
  let rows := alloc.vec.Vec.mk (s.udp.rows.slice.set_opt 0#usize (some { row with tx := q }))
  let t := alloc.vec.Vec.mk (s.entries.slice.set_opt 0#usize
    (some { entry with pending := { entry.pending with len := core.num.Usize.MAX, bootstrap := false } }))
  { s with udp := { s.udp with rows }, entries := t }

private theorem send_slice_first (s : OwnedUdp) (h : sockets.UdpHandle) (row : Row)
    (entry : sockets.UdpEntry) (data : Slice U8) (ip src : Array U8 4#usize) (toPort : U16)
    (q' : TxQueue)
    (handle : sockets.udp.UdpSockets.row_of udpMemory s h = ok (.Ok 0#usize))
    (entryRead : s.entries.slice.val[0]? = some entry)
    (rowRead : s.udp.rows.slice.val[0]? = some row)
    {RS MS : Std.Usize} (st : fictionet_stack.Stack RS MS) {asked : Option addresses.Address}
    (ends : UdpEndsNow udpMemory s st 0#usize entry.df_mode ⟨⟨.V4 ip, toPort⟩, asked⟩ data.len
      (.Ok (.V4 src, .V4 ip, .Unchecked)))
    (push : Queue.push metaRead metaWrite payloadRead payloadWrite row.tx (.V4 src)
      (.V4 ip) toPort (.Outbound row.port .Unchecked 0#u8 entry.hop_limit entry.df_mode) data =
      ok (true, q')) :
    sockets.udp_calls.UdpSockets.send_slice udpMemory s st h data ⟨⟨.V4 ip, toPort⟩, asked⟩ =
      ok (.Ok (), afterSend s row entry q') :=
  udpSockets_send_slice_of_push (es := s.entries.slice) (entriesBack := alloc.vec.Vec.mk) handle rfl entryRead
    ends (mutable_row s row rowRead) push

/-- Call public `send_slice` through the owned socket set's mutable UDP view. -/
def ownedUdpSend (ss : AppVecSockets) {RS MS : Std.Usize} (st : fictionet_stack.Stack RS MS) (h : sockets.UdpHandle) (data : Slice U8)
    (dest : sockets.udp.UdpTo) : Result (core.result.Result Unit sockets.udp.UdpSendError × AppVecSockets) := do
  let (udp, put) ← sockets.SocketSet.udp_mut vecTcpSocketsMemory (vecUdpSocketsMemory .Off) ss
  let (answer, next) ← sockets.udp_calls.UdpSockets.send_slice (vecUdpSocketsMemory .Off) udp st h data dest
  ok (answer, put next)

/-- The send of the UDP table that `ownedUdpSend` ran, and the set with that table. -/
theorem ownedUdpSend_run {s s' : AppVecSockets} {h : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {answer : core.result.Result Unit sockets.udp.UdpSendError} {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (ran : ownedUdpSend s st h data to_ = ok (answer, s')) :
    ∃ next, sockets.udp_calls.UdpSockets.send_slice udpMemory s.udp st h data to_ = ok (answer, next) ∧
      s' = { s with udp := next } := by
  unfold ownedUdpSend at ran
  rw [StackEffect.socket_set_udp_mut_eq, Std.bind_ok] at ran
  obtain ⟨⟨_, next⟩, run, done⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj done
  exact ⟨next, run, rfl⟩

private theorem send_owned (ss : AppVecSockets) (h : sockets.UdpHandle) (data : Slice U8)
    (dest : sockets.udp.UdpTo) (next : OwnedUdp)
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (run : sockets.udp_calls.UdpSockets.send_slice udpMemory ss.udp st h data dest = ok (.Ok (), next)) :
    ownedUdpSend ss st h data dest = ok (.Ok (), { ss with udp := next }) := by
  unfold ownedUdpSend
  exact thenOk (a := (ss.udp, fun udp => { ss with udp })) rfl (thenOk run rfl)

/-- The owned pair can bind two ports and queue a nonempty IPv4 datagram
through the first public handle. The call names no source: the datagram carries `src`, the one the
stack answers for the destination. The final first
row holds exactly the supplied payload and destination port, and the second row is still empty. -/
theorem standard_owned_udp_pair_send {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {mtu : U32} {ss s₁ s₂ : AppVecSockets} {a b : sockets.UdpHandle}
    (start : StandardOwnedSocketStart id tcpKey udpKey mtu ss)
    (pair : StandardOwnedUdpPair ss s₁ s₂ a b)
    (portA portB : U16) (nonzeroA : portA ≠ 0#u16) (nonzeroB : portB ≠ 0#u16)
    (differentPorts : portA ≠ portB)
    (ip src : Array U8 4#usize) (remoteValid : core.num.U32.from_be_bytes ip ≠ 0#u32)
    (data : Slice U8) (nonempty : 0 < data.length) (fits : data.length ≤ 1452) :
    ∃ (s₃ s₄ s₅ : AppVecSockets) (rowA rowB : Row) (m : Meta) (met : Slice Meta) (pay payloadRun : Slice U8),
      ownedUdpBind s₂ a portA = ok (.Ok (), s₃) ∧
      ownedUdpBind s₃ b portB = ok (.Ok (), s₄) ∧
      (∀ (RS MS : Std.Usize) (st : fictionet_stack.Stack RS MS), st.ip.host.v4_len.val ≤ 4 →
        UdpSourceFor st (.V4 ip) (some (.V4 src)) →
        ownedUdpSend s₄ st a data ⟨⟨.V4 ip, portB⟩, none⟩ = ok (.Ok (), s₅)) ∧
      s₅.udp.udp.rows.slice.val = [rowA, rowB] ∧
      rowA.port = portA ∧ rowB.port = portB ∧
      UdpQueue.View metaRead payloadRead rowA.tx [m] met pay ∧
      m.local = .V4 src ∧ m.remote = .V4 ip ∧ m.port = portB ∧
      Queue.front metaRead metaWrite payloadRead payloadWrite rowA.tx = ok (some m) ∧
      Queue.front_run metaRead metaWrite payloadRead payloadWrite rowA.tx = ok payloadRun ∧
      payloadRun.val = data.val ∧ payloadRun.val ≠ [] ∧
      rowA.rx.len = 0#usize ∧ rowB.rx.len = 0#usize ∧ rowB.tx.len = 0#usize ∧
      s₅.udp.entries = s₂.udp.entries ∧
      sockets.udp.UdpSockets.row_of (vecUdpSocketsMemory .Off) s₅.udp a = ok (.Ok 0#usize) ∧
      sockets.udp.UdpSockets.row_of (vecUdpSocketsMemory .Off) s₅.udp b = ok (.Ok 1#usize) ∧
      rowA.address = none ∧ rowB.address = none ∧
      m.entry = .Outbound portA .Unchecked 0#u8 none .Want ∧
      m.len = data.len ∧ OwnedSocketIdle s₅ ∧ s₅.udp.count = 2#usize ∧
      rowA.remote = none ∧ OwnedUdpReceiveSpace rowB := by
  obtain ⟨s₃, s₄, rowA, rowB, bindA, bindB, rows, atA, atB, _, emptyRxA, emptyRxB, emptyTxA, emptyTxB,
    addrA, checkedA, txStart, txTail, metaSize, paySize, entries, payload4Max, lookupA, addrB, idle,
    count, remoteA, spaceB, ordinaryA, _⟩ :=
    standard_owned_udp_pair_bind start pair portA portB nonzeroA nonzeroB differentPorts
  let e := { sockets.UdpEntry.EMPTY with tag := a.tag, generation := 1#u32, state := sockets.Use.Named }
  have firstEntry : s₄.udp.entries.slice.val[0]? = some e := by rw [entries, pair.entries]; rfl
  have firstRow : s₄.udp.udp.rows.slice.val[0]? = some rowA := by rw [rows]; rfl
  let outbound := Entry.Outbound rowA.port .Unchecked 0#u8 e.hop_limit e.df_mode
  obtain ⟨q', at', waited, meta', pay', push, queued⟩ := push_nonempty rowA.tx
    (owned_udp_empty_queue_view rowA.tx emptyTxA txStart txTail metaSize paySize)
    paySize src (.V4 ip) portB outbound data fits
  let next := afterSend s₄.udp rowA e q'
  let s₅ : AppVecSockets := { s₄ with udp := next }
  let rowA' := { rowA with tx := q' }
  have small : data.len.val ≤ s₄.udp.payload4_max.val := by
    rw [payload4Max]
    change data.len.val ≤ Usize.max
    scalar_tac
  have notDo : e.df_mode ≠ .Do := by
    change sockets.UdpEntry.EMPTY.df_mode ≠ .Do
    unfold sockets.UdpEntry.EMPTY
    nofun
  have readRow := rowsLawful_row_of_row_mut (vecUdpStorageLaws .Off).rows (mutable_row s₄.udp rowA firstRow)
  have afterRows : s₅.udp.udp.rows.slice.val = [rowA', rowB] := by
    change (s₄.udp.udp.rows.slice.set_opt 0#usize (some rowA')).val = _
    rw [Slice.set_opt_val_eq, CodecMeaning.set_opt_some, rows]
    rfl
  have keptEntries : s₅.udp.entries = s₂.udp.entries := by
    apply congrArg alloc.vec.Vec.mk
    apply Slice.ext
    change (s₄.udp.entries.slice.set_opt 0#usize
      (some { e with pending := { e.pending with len := core.num.Usize.MAX, bootstrap := false } })).val =
      s₂.udp.entries.slice.val
    have noPlace : { e.pending with len := core.num.Usize.MAX, bootstrap := false } = e.pending := by
      unfold e sockets.UdpEntry.EMPTY sockets.udp.Pending.NONE
      rfl
    rw [Slice.set_opt_val_eq, CodecMeaning.set_opt_some, entries, pair.entries, noPlace]
    rfl
  have sameLookup (h : sockets.UdpHandle) :
      sockets.udp.UdpSockets.row_of udpMemory s₅.udp h =
        sockets.udp.UdpSockets.row_of udpMemory s₂.udp h := by
    unfold sockets.udp.UdpSockets.row_of
    rw [keptEntries]
  obtain ⟨_, _, firstLookup, secondLookup⟩ := standard_owned_udp_pair_lookup pair
  have bytes : data.val ≠ [] := by
    intro empty
    change 0 < data.val.length at nonempty
    simp [empty] at nonempty
  obtain rfl := List.map_eq_nil_iff.mp queued.older
  obtain ⟨payloadRun, reads, octets⟩ :=
    UdpQueue.front_run_view metaRead metaWrite payloadRead payloadWrite queued.view
  have exactBytes := octets.trans queued.newest
  exact ⟨s₃, s₄, s₅, rowA', rowB, _, meta', pay', payloadRun, bindA, bindB,
    fun _ _ st addresses picked => send_owned s₄ a data _ next
      (send_slice_first s₄.udp a rowA e data ip src portB q' lookupA firstEntry firstRow st
        (.of_chosen4 notDo readRow addrA (atA ▸ nonzeroA) nonzeroB remoteValid small addresses picked) push),
    afterRows, atA, atB, queued.view,
    rfl, rfl, rfl, UdpQueue.front_view metaRead metaWrite payloadRead payloadWrite queued.view,
    reads, exactBytes, exactBytes ▸ bytes, emptyRxA, emptyRxB, emptyTxB, keptEntries,
    (sameLookup a).trans firstLookup, (sameLookup b).trans secondLookup, addrA, addrB,
    (by change outbound = _; unfold outbound e sockets.UdpEntry.EMPTY; rw [atA]), rfl,
    ⟨idle.tcpDeferred, idle.tcpReports, idle.udpDeferred, idle.udpError, idle.generation, idle.tcpIdle, idle.tcpFacade⟩, count, remoteA, spaceB⟩

#print axioms ownedUdpSend
#print axioms standard_owned_udp_pair_send

end StackGlue.Poll
