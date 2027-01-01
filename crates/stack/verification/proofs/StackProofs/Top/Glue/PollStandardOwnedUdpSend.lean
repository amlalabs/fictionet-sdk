import StackProofs.Top.Glue.UdpSendSliceCall
import StackProofs.Top.Glue.PollRowsWriteBack
import StackProofs.Top.Glue.PollStandardOwnedUdpBind
import StackProofs.Top.Glue.UdpSendChosen
import UdpLayer.Lemmas.Queue

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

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
  exact
  { hmeta := rfl, hpay := rfl, len := zero, room := by omega, start := fun some_ => by rw [start]; exact some_
    slots := fun _ below => by simp at below, layout := by rw [tail]; rfl
    fitsP := by rw [payloadSize]; scalar_tac
    fitsM := by rw [metaSize]; scalar_tac }

private theorem push_nonempty (q : TxQueue)
    (v : UdpQueue.View metaRead payloadRead q [] q.meta.slice q.payload.slice)
    (metaSize : q.meta.slice.length = 2) (payloadSize : q.payload.slice.length = 1452)
    (src : Array U8 4#usize) (dest : addresses.Address) (port : U16) (outbound : Entry)
    (data : Slice U8) (fits : data.length ≤ 1452) :
    ∃ q' at' waited meta' pay',
      Queue.push metaRead metaWrite payloadRead payloadWrite q (.V4 src) dest port outbound noOptions data =
        ok (true, q') ∧
      UdpLayerTop.Joined metaRead payloadRead q' [] q.payload.slice (.V4 src) dest port outbound
        (Slice.len data) data.val at' waited meta' pay' := by
  obtain ⟨okPush, q', runRan, run⟩ := UdpLayerTop.push_joins metaRead metaWrite payloadRead payloadWrite
    (vecUdpLayerRfcLawfulMeta .Off) (vecUdpLayerRfcLawfulPayload .Off)
    v (.V4 src) dest port outbound (options := noOptions) (data := data) (unit := data) rfl
  have success : okPush = true := by
    cases okPush
    · rcases (run.refused rfl).2 (.of_small (by rw [UdpLayerRfc.slice_len_val]; omega)) with impossible | none_ | tooLarge
      · exact (impossible rfl).elim
      · exact absurd (none_ _ rfl) (by omega)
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
    (some { entry with pending := { entry.pending with len := core.num.Usize.MAX } }))
  { s with udp := { s.udp with rows }, entries := t }

private theorem send_slice_first {im : IpMemory} (s : OwnedUdp) (h : sockets.UdpHandle) (row : Row)
    (entry : sockets.UdpEntry) (data : Slice U8) (ip src : Array U8 4#usize) (toPort : U16)
    (q' : TxQueue)
    (handle : sockets.udp.UdpSockets.row_of udpMemory s h = ok (.Ok 0#usize))
    (entryRead : s.entries.slice.val[0]? = some entry) (plain : entry.ip_options.count.len = 0#u8)
    (rowRead : s.udp.rows.slice.val[0]? = some row)
    (i : ifaceOn! lm im) {asked : Option addresses.Address} {check : SourceCheck}
    (ends : UdpEndsNow udpMemory s i.stack 0#usize entry.df_mode ⟨⟨.V4 ip, toPort⟩, asked⟩ data.len
      (.Ok (.V4 src, check)))
    (push : Queue.push metaRead metaWrite payloadRead payloadWrite row.tx (.V4 src)
      (.V4 ip) toPort (.Outbound row.port check 0#u8 entry.hop_limit entry.df_mode .NONE) noOptions data =
      ok (true, q')) :
    sockets.udp_calls.UdpSockets.send_slice udpMemory lm.mem im.mem s i h data ⟨⟨.V4 ip, toPort⟩, asked⟩ =
      ok (.Ok (), afterSend s row entry q') :=
  udpSockets_send_slice_of_push (es := s.entries.slice) (entriesBack := alloc.vec.Vec.mk) handle rfl entryRead
    plain ends (mutable_row s row rowRead) push

/-- Call public `send_slice` through the owned socket set's mutable UDP view. -/
def ownedUdpSend {im : IpMemory} (ss : AppVecSockets) (i : ifaceOn! lm im) (h : sockets.UdpHandle) (data : Slice U8)
    (dest : sockets.udp.UdpTo) : Result (core.result.Result Unit sockets.udp.UdpSendError × AppVecSockets) := do
  let (udp, put) ← sockets.SocketSet.udp_mut vecTcpSocketsMemory (vecUdpSocketsMemory .Off) ss
  let (answer, next) ← sockets.udp_calls.UdpSockets.send_slice (vecUdpSocketsMemory .Off) lm.mem im.mem udp i h data dest
  ok (answer, put next)

/-- The send of the UDP table that `ownedUdpSend` ran, and the set with that table. -/
theorem ownedUdpSend_run {im : IpMemory} {s s' : AppVecSockets} {h : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {answer : core.result.Result Unit sockets.udp.UdpSendError} {i : ifaceOn! lm im}
    (ran : ownedUdpSend s i h data to_ = ok (answer, s')) :
    ∃ next, sockets.udp_calls.UdpSockets.send_slice udpMemory lm.mem im.mem s.udp i h data to_ = ok (answer, next) ∧
      s' = { s with udp := next } := by
  unfold ownedUdpSend at ran
  rw [StackEffect.socket_set_udp_mut_eq, Std.bind_ok] at ran
  obtain ⟨⟨_, next⟩, run, done⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj done
  exact ⟨next, run, rfl⟩

private theorem send_owned {im : IpMemory} (ss : AppVecSockets) (h : sockets.UdpHandle) (data : Slice U8)
    (dest : sockets.udp.UdpTo) (next : OwnedUdp)
    {i : ifaceOn! lm im}
    (run : sockets.udp_calls.UdpSockets.send_slice udpMemory lm.mem im.mem ss.udp i h data dest = ok (.Ok (), next)) :
    ownedUdpSend ss i h data dest = ok (.Ok (), { ss with udp := next }) := by
  unfold ownedUdpSend
  exact thenOk (a := (ss.udp, fun udp => { ss with udp })) rfl (thenOk run rfl)

/-- The first of two owned sockets, bound and with nothing queued, sends one datagram that names no source.
It is queued with `src`, the source the stack answers for the destination, under the socket's own check when
that is the interface's source and unchecked otherwise. Only that socket's queue changes. -/
theorem owned_udp_first_send {ss : AppVecSockets} {a : sockets.UdpHandle} {rowA rowB : Row} {check : SourceCheck}
    (rows : ss.udp.udp.rows.slice.val = [rowA, rowB])
    (named : ss.udp.entries.slice.val[0]? =
      some { sockets.UdpEntry.EMPTY with tag := a.tag, generation := 1#u32, state := sockets.Use.Named })
    (lookup : sockets.udp.UdpSockets.row_of udpMemory ss.udp a = ok (.Ok 0#usize))
    (wild : rowA.address = none) (bound : rowA.port ≠ 0#u16)
    (empty : rowA.tx.len = 0#usize) (first : rowA.tx.start = 0#usize) (tail : rowA.tx.tail = 0#usize)
    (metaSize : rowA.tx.meta.slice.length = 2) (paySize : rowA.tx.payload.slice.length = 1452)
    (ip src : Array U8 4#usize) (remoteValid : remoteGiven (.V4 ip))
    (toPort : U16) (nonzero : toPort ≠ 0#u16) (data : Slice U8) (fits : data.length ≤ 1452)
    (given : (if core.num.U32.from_be_bytes src = ss.udp.udp.source4 then rowA.checked4 else .Unchecked) = check)
    (judged : check ≠ .Unspecified) :
    ∃ (next : AppVecSockets) (q : TxQueue) (m : Meta) (met : Slice Meta) (pay payloadRun : Slice U8),
      (∀ (im : IpMemory) (i : ifaceOn! lm im), i.stack.ip.host.v4_len.val ≤ 4 →
        UdpSourceFor i.stack (.V4 ip) (some (.V4 src)) → Stack.reaches lm.mem im.mem i.stack (.V4 src) (.V4 ip) = ok true →
        data.length ≤ (udpLimits i.stack).1.val →
        ownedUdpSend ss i a data ⟨⟨.V4 ip, toPort⟩, none⟩ = ok (.Ok (), next)) ∧
      next = { ss with udp := { ss.udp with udp := { ss.udp.udp with rows := next.udp.udp.rows } } } ∧
      next.udp.udp.rows.slice.val = [{ rowA with tx := q }, rowB] ∧
      UdpQueue.View metaRead payloadRead q [m] met pay ∧
      m.local = .V4 src ∧ m.remote = .V4 ip ∧ m.port = toPort ∧ m.len = data.len ∧
      m.entry = .Outbound rowA.port check 0#u8 none .Want .NONE ∧
      Queue.front_run metaRead metaWrite payloadRead payloadWrite q = ok payloadRun ∧
      payloadRun.val = data.val := by
  let e := { sockets.UdpEntry.EMPTY with tag := a.tag, generation := 1#u32, state := sockets.Use.Named }
  have firstRow : ss.udp.udp.rows.slice.val[0]? = some rowA := by rw [rows]; rfl
  obtain ⟨q, at', waited, meta', pay', push, queued⟩ := push_nonempty rowA.tx
    (owned_udp_empty_queue_view rowA.tx empty first tail metaSize paySize) metaSize
    paySize src (.V4 ip) toPort (.Outbound rowA.port check 0#u8 e.hop_limit e.df_mode .NONE) data fits
  have notDo : e.df_mode ≠ .Do := by
    change sockets.UdpEntry.EMPTY.df_mode ≠ .Do
    unfold sockets.UdpEntry.EMPTY
    nofun
  have plain : e.ip_options.count.len = 0#u8 := by
    simp only [e, sockets.UdpEntry.EMPTY, fictionet_layer_ip.options4.SendOptions.NONE, DatagramsEffect.none_len]
  have keptEntries : (afterSend ss.udp rowA e q).entries = ss.udp.entries := by
    apply congrArg alloc.vec.Vec.mk
    apply Slice.ext
    have noPlace : { e.pending with len := core.num.Usize.MAX } = e.pending := by
      unfold e sockets.UdpEntry.EMPTY sockets.udp.Pending.NONE
      rfl
    obtain ⟨inside, same_⟩ := List.getElem?_eq_some_iff.mp named
    rw [Slice.set_opt_val_eq, CodecMeaning.set_opt_some, noPlace]
    exact (congrArg _ same_.symm).trans (List.set_getElem_self inside)
  have readRow := rowsLawful_row_of_row_mut (vecUdpStorageLaws .Off).rows (mutable_row ss.udp rowA firstRow)
  obtain rfl := List.map_eq_nil_iff.mp queued.older
  obtain ⟨payloadRun, reads, octets⟩ :=
    UdpQueue.front_run_view metaRead metaWrite payloadRead payloadWrite queued.view
  refine ⟨{ ss with udp := afterSend ss.udp rowA e q }, q, _, meta', pay', payloadRun,
    fun _ i addresses picked reaches short => send_owned ss a data _ _
      (send_slice_first ss.udp a rowA e data ip src toPort q lookup named plain firstRow i
        (.of_chosen4 notDo readRow wild bound nonzero remoteValid short addresses picked given judged reaches) push),
    ?_, ?_, queued.view, rfl, rfl, rfl, rfl, ?_, reads, octets.trans queued.newest⟩
  · exact congrArg (fun entries => { ss with udp := { afterSend ss.udp rowA e q with entries } }) keptEntries
  · change (ss.udp.udp.rows.slice.set_opt 0#usize (some { rowA with tx := q })).val = _
    rw [Slice.set_opt_val_eq, CodecMeaning.set_opt_some, rows]
    rfl
  · unfold e sockets.UdpEntry.EMPTY
    rfl

#print axioms ownedUdpSend
#print axioms owned_udp_first_send
end StackGlue.Poll
