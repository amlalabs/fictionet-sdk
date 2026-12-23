import StackProofs.Top.Glue.PollUdpSendLimits
import StackProofs.Top.Glue.PollStandardOwnedUdpBind
import UdpLayer.Lemmas.Queue
import StackProofs.Top.Glue.UdpStackHolds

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

private abbrev wildcardAddress : addresses.Address := .V4 (Array.repeat 4#usize 0#u8)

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
    (dest : addresses.Address) (port : U16) (outbound : Entry)
    (data : Slice U8) (fits : data.length ≤ 1452) :
    ∃ q' at' meta' pay',
      Queue.push metaRead metaWrite payloadRead payloadWrite q wildcardAddress dest port outbound data =
        ok (true, q') ∧
      UdpQueue.PushTxQueued metaRead payloadRead [] q' wildcardAddress dest port outbound
        data q.payload.slice at' meta' pay' := by
  obtain ⟨okPush, q', run⟩ := UdpQueue.push_tx_view metaRead metaWrite payloadRead payloadWrite
    (vecUdpLayerRfcLawfulMeta .Off) (vecUdpLayerRfcLawfulPayload .Off)
    v wildcardAddress dest port outbound data
  have success : okPush = true := by
    cases okPush
    · rcases (run.full rfl).2 with impossible | tooLarge
      · exact (impossible rfl).elim
      · omega
    · rfl
  obtain ⟨at', meta', pay', result⟩ := run.queued success
  exact ⟨q', at', meta', pay', success ▸ run.call, result⟩

private theorem send_ends (s : OwnedUdp) (row : Row) (fromPort toPort : U16)
    (ip : Array U8 4#usize) (data : Slice U8)
    (sourcePort : row.port = fromPort) (loc : row.address = none)
    (check4 : row.checked4 = .Unchecked)
    (fromValid : fromPort ≠ 0#u16) (toValid : toPort ≠ 0#u16)
    (remoteValid : core.num.U32.from_be_bytes ip ≠ 0#u32)
    (payload4Max : s.payload4_max = core.num.Usize.MAX) :
    sockets.udp_calls.ends_of metaRead metaWrite payloadRead payloadWrite row
      ⟨⟨.V4 ip, toPort⟩, none⟩ data.len (s.payload4_max, s.payload6_max) =
      ok (.Ok (wildcardAddress, .V4 ip, .Unchecked)) := by
  have sizeOk : ¬ data.len > core.num.Usize.MAX := by
    change ¬ core.num.Usize.MAX.val < data.len.val
    have maxValue : core.num.Usize.MAX.val = Usize.max := rfl
    rw [maxValue]
    scalar_tac
  unfold sockets.udp_calls.ends_of
  simp only [sourcePort, fromValid, toValid, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    lift, Std.bind_ok, remoteValid, payload4Max, loc, check4]
  change (if data.len > core.num.Usize.MAX then _ else _) = _
  simp only [sizeOk, ↓reduceIte]

private theorem mutable_entry (s : OwnedUdp) (entry : sockets.UdpEntry)
    (read : s.entries.slice.val[0]? = some entry) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.UdpEntry)
      s.entries.slice 0#usize = ok (some entry, fun next => s.entries.slice.set_opt 0#usize next) := by
  unfold core.slice.Slice.get_mut
  rw [← read]
  rfl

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

private theorem send_slice_first (s : OwnedUdp) (h : sockets.UdpHandle) (row : Row)
    (entry : sockets.UdpEntry) (data : Slice U8) (ip : Array U8 4#usize) (toPort : U16)
    (q' : TxQueue)
    (handle : sockets.udp.UdpSockets.row_of udpMemory s h = ok (.Ok 0#usize))
    (entryRead : s.entries.slice.val[0]? = some entry)
    (rowRead : s.udp.rows.slice.val[0]? = some row) (mode : entry.df_mode ≠ .Do)
    (ends : sockets.udp_calls.ends_of metaRead metaWrite payloadRead payloadWrite row
      ⟨⟨.V4 ip, toPort⟩, none⟩ data.len (s.payload4_max, s.payload6_max) =
      ok (.Ok (wildcardAddress, .V4 ip, .Unchecked)))
    (push : Queue.push metaRead metaWrite payloadRead payloadWrite row.tx wildcardAddress
      (.V4 ip) toPort (.Outbound row.port .Unchecked 0#u8 entry.hop_limit entry.df_mode) data =
      ok (true, q')) {RS MS : Std.Usize} (st : fictionet_stack.Stack RS MS) (hSrc : st.sources.1 ≠ 0#u32) :
    sockets.udp_calls.UdpSockets.send_slice udpMemory s st h data ⟨⟨.V4 ip, toPort⟩, none⟩ =
      ok (.Ok (), afterSend s row entry q') := by
  unfold sockets.udp_calls.UdpSockets.send_slice
  apply thenOk handle
  have write : udpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst.as_mut s.entries =
      ok (s.entries.slice, alloc.vec.Vec.mk) := rfl
  apply thenOk write
  apply thenOk (mutable_entry s entry entryRead)
  apply thenOk (limits_to_of_not_do _ st mode _)
  apply thenOk (mutable_row s row rowRead)
  apply thenOk ends
  have branch : core.result.Result.Insts.CoreOpsTry.branch
      (.Ok (wildcardAddress, addresses.Address.V4 ip, SourceCheck.Unchecked) :
        core.result.Result _ sockets.udp.UdpSendError) =
      ok (.Continue (wildcardAddress, addresses.Address.V4 ip, SourceCheck.Unchecked)) := rfl
  apply thenOk branch
  apply thenOk (a := false) rfl
  have kept : sockets.udp_calls.unheld st wildcardAddress = ok false :=
    unheld_of_udpStackHolds (udpStackHolds_v4_zero hSrc)
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply thenOk kept
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply thenOk push
  rfl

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
through the first public handle. The final first row holds exactly the supplied
payload and destination port, and the second row is still empty. -/
theorem standard_owned_udp_pair_send {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {mtu : U32} {ss s₁ s₂ : AppVecSockets} {a b : sockets.UdpHandle}
    (start : StandardOwnedSocketStart id tcpKey udpKey mtu ss)
    (pair : StandardOwnedUdpPair ss s₁ s₂ a b)
    (portA portB : U16) (nonzeroA : portA ≠ 0#u16) (nonzeroB : portB ≠ 0#u16)
    (differentPorts : portA ≠ portB)
    (ip : Array U8 4#usize) (remoteValid : core.num.U32.from_be_bytes ip ≠ 0#u32)
    (data : Slice U8) (nonempty : 0 < data.length) (fits : data.length ≤ 1452) :
    ∃ (s₃ s₄ s₅ : AppVecSockets) (rowA rowB : Row) (m : Meta) (met : Slice Meta) (pay payloadRun : Slice U8),
      ownedUdpBind s₂ a portA = ok (.Ok (), s₃) ∧
      ownedUdpBind s₃ b portB = ok (.Ok (), s₄) ∧
      (∀ (RS MS : Std.Usize) (st : fictionet_stack.Stack RS MS), st.sources.1 ≠ 0#u32 →
        ownedUdpSend s₄ st a data ⟨⟨.V4 ip, portB⟩, none⟩ = ok (.Ok (), s₅)) ∧
      s₅.udp.udp.rows.slice.val = [rowA, rowB] ∧
      rowA.port = portA ∧ rowB.port = portB ∧
      UdpQueue.View metaRead payloadRead rowA.tx [m] met pay ∧
      m.local = wildcardAddress ∧ m.remote = .V4 ip ∧ m.port = portB ∧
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
    addrA, checkedA, txStart, txTail, metaSize, paySize, entries, payload4Max, lookupA, addrB, idle, count, remoteA, spaceB, _⟩ :=
    standard_owned_udp_pair_bind start pair portA portB nonzeroA nonzeroB differentPorts
  let e := { sockets.UdpEntry.EMPTY with tag := a.tag, generation := 1#u32, state := sockets.Use.Named }
  have firstEntry : s₄.udp.entries.slice.val[0]? = some e := by rw [entries, pair.entries]; rfl
  have firstRow : s₄.udp.udp.rows.slice.val[0]? = some rowA := by rw [rows]; rfl
  let outbound := Entry.Outbound rowA.port .Unchecked 0#u8 e.hop_limit e.df_mode
  obtain ⟨q', at', meta', pay', push, queued⟩ := push_nonempty rowA.tx
    (owned_udp_empty_queue_view rowA.tx emptyTxA txStart txTail metaSize paySize)
    paySize (.V4 ip) portB outbound data fits
  let next := afterSend s₄.udp rowA e q'
  let s₅ : AppVecSockets := { s₄ with udp := next }
  let rowA' := { rowA with tx := q' }
  have ends := send_ends s₄.udp rowA portA portB ip data atA addrA checkedA nonzeroA nonzeroB
    remoteValid payload4Max
  have notDo : e.df_mode ≠ .Do := by
    change sockets.UdpEntry.EMPTY.df_mode ≠ .Do
    unfold sockets.UdpEntry.EMPTY
    nofun
  have run := fun (RS MS : Std.Usize) (st : fictionet_stack.Stack RS MS) (hSrc : st.sources.1 ≠ 0#u32) =>
    send_slice_first s₄.udp a rowA e data ip portB q' lookupA firstEntry firstRow notDo ends push st hSrc
  have afterRows : s₅.udp.udp.rows.slice.val = [rowA', rowB] := by
    change (s₄.udp.udp.rows.slice.set_opt 0#usize (some rowA')).val = _
    rw [Slice.set_opt_val_eq, CodecMeaning.set_opt_some, rows]
    rfl
  have keptEntries : s₅.udp.entries = s₂.udp.entries := by
    apply congrArg alloc.vec.Vec.mk
    apply Slice.ext
    change (s₄.udp.entries.slice.set_opt 0#usize
      (some { e with pending := { e.pending with len := core.num.Usize.MAX } })).val =
      s₂.udp.entries.slice.val
    have noPending : e.pending.len = core.num.Usize.MAX := by
      unfold e sockets.UdpEntry.EMPTY sockets.udp.Pending.NONE
      rfl
    rw [Slice.set_opt_val_eq, CodecMeaning.set_opt_some, entries, pair.entries, ← noPending]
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
  obtain ⟨payloadRun, reads, octets⟩ :=
    UdpQueue.front_run_view metaRead metaWrite payloadRead payloadWrite queued.view
  have exactBytes := octets.trans queued.reads
  exact ⟨s₃, s₄, s₅, rowA', rowB, _, meta', pay', payloadRun, bindA, bindB,
    fun RS MS st hSrc => send_owned s₄ a data _ next (run RS MS st hSrc), afterRows, atA, atB, queued.view,
    rfl, rfl, rfl, UdpQueue.front_view metaRead metaWrite payloadRead payloadWrite queued.view,
    reads, exactBytes, exactBytes ▸ bytes, emptyRxA, emptyRxB, emptyTxB, keptEntries,
    (sameLookup a).trans firstLookup, (sameLookup b).trans secondLookup, addrA, addrB,
    (by change outbound = _; unfold outbound e sockets.UdpEntry.EMPTY; rw [atA]), rfl,
    ⟨idle.tcpDeferred, idle.tcpReports, idle.udpDeferred, idle.udpError, idle.generation, idle.tcpIdle, idle.tcpFacade⟩, count, remoteA, spaceB⟩

#print axioms ownedUdpSend
#print axioms standard_owned_udp_pair_send

end StackGlue.Poll
