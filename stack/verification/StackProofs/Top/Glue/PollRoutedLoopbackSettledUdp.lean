import StackProofs.Top.Glue.PollUdpSendLimits
import StackProofs.Top.Glue.PollOwnedUdpNativeAdd
import StackProofs.Top.Glue.PollPublicUdpCheckedBindFixed
import StackProofs.Top.Glue.PollPublicUdpCheckedBindOwnedRows
import StackProofs.Top.Glue.PollRoutedLoopbackReaddressReadback
import StackProofs.Top.Glue.UdpStackHolds

/-! # Routed bare-IP loopback: UDP calls on a polled socket set

On a socket set the routed loopback's poll has synchronized, the actual
`add_udp` pair, two binds and one send. The set keeps the installed IPv4
source and payload limit, so both binds hold the source at once and the send
queues an already checked datagram. Only the UDP rows, the handle entries and
the socket count change. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev udpMemory := vecUdpSocketsMemory .Off
private abbrev mem := vecUdpMemory .Off
private abbrev TxQueue := Queue (alloc.vec.Vec Meta) (alloc.vec.Vec U8)
private abbrev OwnedUdp := sockets.udp.UdpSockets Unit (alloc.vec.Vec sockets.UdpEntry)
    (alloc.vec.Vec Meta) (alloc.vec.Vec U8) (alloc.vec.Vec RoutedUdpRow) UdpAddresses
private abbrev metaRead := mem.coreconvertAsRefSelf_MetaSliceMetaInst
private abbrev metaWrite := mem.coreconvertAsMutSelf_MetaSliceMetaInst
private abbrev payloadRead := mem.coreconvertAsRefSelf_PayloadSliceU8Inst
private abbrev payloadWrite := mem.coreconvertAsMutSelf_PayloadSliceU8Inst
private abbrev wildcardAddress : addresses.Address := .V4 (Array.repeat 4#usize 0#u8)

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private theorem vec_ext {α : Type} (v w : alloc.vec.Vec α) (same : v.slice.val = w.slice.val) : v = w := by
  obtain ⟨a⟩ := v
  obtain ⟨b⟩ := w
  change a.val = b.val at same
  congr 1
  apply Slice.ext
  exact same

private theorem lookup_frame (s t : OwnedUdp) (h : sockets.UdpHandle) (entries : s.entries = t.entries) :
    sockets.udp.UdpSockets.row_of udpMemory s h = sockets.udp.UdpSockets.row_of udpMemory t h := by
  unfold sockets.udp.UdpSockets.row_of
  rw [entries]

/-- A wildcard row bound to `port` while the IPv4 source is installed. -/
private def openRow (row : RoutedUdpRow) (port : U16) : RoutedUdpRow :=
  { row with
    port
    address := none
    checked4 := .Held
    checked6 := .Unchecked
    remote := none
    bootstrap := .Off }

private def setRow (s : OwnedUdp) (n : Usize) (row : RoutedUdpRow) : OwnedUdp :=
  { s with udp := { s.udp with rows := alloc.vec.Vec.mk (s.udp.rows.slice.set_opt n (some row)) } }

private theorem set_row_values (s : OwnedUdp) (n : Usize) (row : RoutedUdpRow) :
    (setRow s n row).udp.rows.slice.val = s.udp.rows.slice.val.set n.val row := by
  unfold setRow
  rw [Slice.set_opt_val_eq, CodecMeaning.set_opt_some]

private theorem bind_at (s : OwnedUdp) (h : sockets.UdpHandle) (n : Usize)
    (row : RoutedUdpRow) (port : U16)
    (rowOf : sockets.udp.UdpSockets.row_of udpMemory s h = ok (.Ok n))
    (read : s.udp.rows.slice.val[n.val]? = some row)
    (free : row.port = 0#u16) (empty : row.tx.len = 0#usize)
    (source4 : s.udp.source4 = bareIpLoopbackCidr.address) (source6 : s.udp.source6 = 0#u128)
    (nonzero : port ≠ 0#u16)
    (apart : Udp.port_overlaps mem s.udp ⟨none, port, none⟩ = ok false) :
    sockets.udp_calls.UdpSockets.bind udpMemory s h ⟨none, port⟩ =
      ok (.Ok (), setRow s n (openRow row port)) := by
  let bound : RoutedUdpRow := { row with
    port, address := none, checked4 := .Unchecked, checked6 := .Unchecked, remote := none, bootstrap := .Off }
  have bindRow : Socket.bind metaRead metaWrite payloadRead payloadWrite row ⟨none, port, none⟩ =
      ok (.Bound ⟨none, port, none⟩, bound) := by
    unfold Socket.bind
    simp only [nonzero, ↓reduceIte, UdpEffect.socket_receive_port_eq, Std.bind_ok, bound]
  have checked : Socket.check_source metaRead metaWrite payloadRead payloadWrite mem.AddressListInst
      bound s.udp.source4 s.udp.source6 s.udp.addresses = ok (openRow row port) := by
    rw [source4, source6]
    exact bare_ip_loopback_check_empty_send bound s.udp.addresses rfl empty
  exact udpSockets_checked_wildcard_fixed_bind (udp := udpMemory) rowOf
    (owned_udp_read_row s n row read) free nonzero apart (owned_udp_layer_row_mut s.udp.rows n row read)
    bindRow checked

private theorem bind_owned (ss : AppVecSockets) (h : sockets.UdpHandle) (port : U16) (next : OwnedUdp)
    (call : sockets.udp_calls.UdpSockets.bind udpMemory ss.udp h ⟨none, port⟩ = ok (.Ok (), next)) :
    ownedUdpBind ss h port = ok (.Ok (), { ss with udp := next }) := by
  unfold ownedUdpBind
  exact thenOk (a := (ss.udp, fun udp => { ss with udp })) rfl (thenOk call rfl)

private theorem push_empty (q : TxQueue)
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

private theorem send_first (s : OwnedUdp) (h : sockets.UdpHandle) (row : RoutedUdpRow)
    (entry : sockets.UdpEntry) (data : Slice U8) (ip : Array U8 4#usize) (toPort : U16) (q' : TxQueue)
    (handle : sockets.udp.UdpSockets.row_of udpMemory s h = ok (.Ok 0#usize))
    (entryRead : s.entries.slice.val[0]? = some entry)
    (rowRead : s.udp.rows.slice.val[0]? = some row)
    (fromValid : row.port ≠ 0#u16) (toValid : toPort ≠ 0#u16)
    (loc : row.address = none) (held : row.checked4 = .Held)
    (remoteValid : core.num.U32.from_be_bytes ip ≠ 0#u32)
    (mode : entry.df_mode ≠ .Do) (limit : s.payload4_max = 1472#usize) (fits : data.length ≤ 1472)
    (push : Queue.push metaRead metaWrite payloadRead payloadWrite row.tx wildcardAddress
      (.V4 ip) toPort (.Outbound row.port .Held 0#u8 entry.hop_limit entry.df_mode) data =
      ok (true, q')) {RS MS : Std.Usize} (st : fictionet_stack.Stack RS MS) (hSrc : st.sources.1 ≠ 0#u32) :
    sockets.udp_calls.UdpSockets.send_slice udpMemory s st h data ⟨⟨.V4 ip, toPort⟩, none⟩ =
      ok (.Ok (), { s with
        udp := { s.udp with rows := alloc.vec.Vec.mk (s.udp.rows.slice.set_opt 0#usize (some { row with tx := q' })) }
        entries := alloc.vec.Vec.mk (s.entries.slice.set_opt 0#usize
          (some { entry with pending := { entry.pending with len := core.num.Usize.MAX } })) }) := by
  have ends : sockets.udp_calls.ends_of metaRead metaWrite payloadRead payloadWrite row
      ⟨⟨.V4 ip, toPort⟩, none⟩ data.len (s.payload4_max, s.payload6_max) =
      ok (.Ok (wildcardAddress, .V4 ip, .Held)) := by
    have sizeOk : ¬ data.len > 1472#usize := by
      change ¬ 1472 < data.length
      omega
    unfold sockets.udp_calls.ends_of
    simp only [fromValid, toValid, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      lift, Std.bind_ok, remoteValid, limit, loc, held]
    change (if data.len > 1472#usize then _ else _) = _
    simp only [sizeOk, ↓reduceIte]
  have mutable : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.UdpEntry)
      s.entries.slice 0#usize = ok (some entry, fun next => s.entries.slice.set_opt 0#usize next) := by
    unfold core.slice.Slice.get_mut
    rw [← entryRead]
    rfl
  unfold sockets.udp_calls.UdpSockets.send_slice
  apply thenOk handle
  apply thenOk (a := (s.entries.slice, alloc.vec.Vec.mk)) rfl
  apply thenOk mutable
  apply thenOk (limits_to_of_not_do _ st mode _)
  apply thenOk (owned_udp_layer_row_mut s.udp.rows 0#usize row rowRead)
  apply thenOk ends
  have branch : core.result.Result.Insts.CoreOpsTry.branch
      (.Ok (wildcardAddress, addresses.Address.V4 ip, SourceCheck.Held) :
        core.result.Result _ sockets.udp.UdpSendError) =
      ok (.Continue (wildcardAddress, addresses.Address.V4 ip, SourceCheck.Held)) := rfl
  apply thenOk branch
  apply thenOk (a := false) rfl
  have kept : sockets.udp_calls.unheld st wildcardAddress = ok false :=
    unheld_of_udpStackHolds (udpStackHolds_v4_zero hSrc)
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply thenOk kept
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply thenOk push
  rfl

private theorem send_owned (ss : AppVecSockets) (h : sockets.UdpHandle) (data : Slice U8)
    (dest : sockets.udp.UdpTo) (next : OwnedUdp)
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (run : sockets.udp_calls.UdpSockets.send_slice udpMemory ss.udp st h data dest = ok (.Ok (), next)) :
    ownedUdpSend ss st h data dest = ok (.Ok (), { ss with udp := next }) := by
  unfold ownedUdpSend
  exact thenOk (a := (ss.udp, fun udp => { ss with udp })) rfl (thenOk run rfl)

/-- On a synchronized socket set with unused UDP storage, the actual
`add_udp` pair, two binds and one send queue exactly `data` on the first row,
with its IPv4 source already held. Everything outside the rows, the handle
entries and the socket count is unchanged. -/
theorem routed_settled_udp_send (ss : AppVecSockets) (synced : RoutedSyncedSockets ss)
    (unused : RoutedUnusedUdp ss) (portA portB : U16) (nonzeroA : portA ≠ 0#u16) (nonzeroB : portB ≠ 0#u16)
    (distinctPorts : portA ≠ portB)
    (ip : Array U8 4#usize) (remoteValid : core.num.U32.from_be_bytes ip ≠ 0#u32)
    (data : Slice U8) (fits : data.length ≤ 1452) :
    ∃ (s₁ s₂ s₃ s₄ queued : AppVecSockets) (a b : sockets.UdpHandle) (rowA rowB : RoutedUdpRow)
      (m : Meta) (met : Slice Meta) (pay : Slice U8),
      sockets.SocketSet.add_udp vecTcpSocketsMemory (vecUdpSocketsMemory .Off) ss = ok (.Ok a, s₁) ∧
      sockets.SocketSet.add_udp vecTcpSocketsMemory (vecUdpSocketsMemory .Off) s₁ = ok (.Ok b, s₂) ∧
      a ≠ b ∧
      ownedUdpBind s₂ a portA = ok (.Ok (), s₃) ∧ ownedUdpBind s₃ b portB = ok (.Ok (), s₄) ∧
      (∀ (RS MS : Std.Usize) (st : fictionet_stack.Stack RS MS), st.sources.1 ≠ 0#u32 →
        ownedUdpSend s₄ st a data ⟨⟨.V4 ip, portB⟩, none⟩ = ok (.Ok (), queued)) ∧
      queued.udp.udp.rows.slice.val = [rowA, rowB] ∧ rowA.port = portA ∧ rowB.port = portB ∧
      UdpQueue.View metaRead payloadRead rowA.tx [m] met pay ∧
      m.local = wildcardAddress ∧ m.remote = .V4 ip ∧ m.port = portB ∧ m.len = data.len ∧
      m.entry = .Outbound portA .Held 0#u8 none .Want ∧ UdpQueue.octetsOf pay.val m = data.val ∧
      rowA.rx.len = 0#usize ∧ rowB.rx.len = 0#usize ∧ rowB.tx.len = 0#usize ∧
      queued.udp.entries = s₂.udp.entries ∧ queued.udp.count = 2#usize ∧
      queued = { ss with udp := { ss.udp with
        entries := queued.udp.entries
        count := queued.udp.count
        udp := { ss.udp.udp with rows := queued.udp.udp.rows } } } := by
  obtain ⟨x, rows, free, emptyRx, emptyTx, txStart, txTail, metaSize, paySize⟩ := unused.rows
  have ssRows : sockets.udp.UdpSockets.rows udpMemory ss.udp = ok 2#usize :=
    owned_udp_layer_two_rows ss.udp.udp x x rows
  -- the two `add_udp` calls write only the handle entries and the socket count
  obtain ⟨u₁, u₂, a, b, adds⟩ := owned_udp_two_adds ss.udp ssRows unused.count unused.entries
  obtain ⟨entries₂, rfl⟩ : ∃ e, u₂ = { ss.udp with entries := e, count := 2#usize } := ⟨_, adds.secondFields⟩
  let s₁ : AppVecSockets := { ss with udp := u₁ }
  let s₂ : AppVecSockets := { ss with udp := { ss.udp with entries := entries₂, count := 2#usize } }
  have addA : sockets.SocketSet.add_udp vecTcpSocketsMemory udpMemory ss = ok (.Ok a, s₁) :=
    socketSet_add_udp_of_add adds.first
  have addB : sockets.SocketSet.add_udp vecTcpSocketsMemory udpMemory s₁ = ok (.Ok b, s₂) :=
    socketSet_add_udp_of_add (before := s₁) adds.second
  have distinct : a ≠ b := fun equal => by
    have row := congrArg sockets.UdpHandle.row equal
    rw [adds.firstRow, adds.secondRow] at row
    exact (by decide : (0#u32 : U32) ≠ 1#u32) row
  obtain ⟨_, _, lookupA, lookupB⟩ := adds.lookup
  -- the two binds
  let first := setRow s₂.udp 0#usize (openRow x portA)
  let second := setRow first 1#usize (openRow x portB)
  let s₃ : AppVecSockets := { s₂ with udp := first }
  let s₄ : AppVecSockets := { s₃ with udp := second }
  have rows₂ : s₂.udp.udp.rows.slice.val = [x, x] := rows
  have firstValues : first.udp.rows.slice.val = [openRow x portA, x] := by
    rw [show first = setRow s₂.udp 0#usize (openRow x portA) from rfl, set_row_values, rows₂]
    rfl
  have secondValues : second.udp.rows.slice.val = [openRow x portA, openRow x portB] := by
    rw [show second = setRow first 1#usize (openRow x portB) from rfl, set_row_values, firstValues]
    rfl
  have apartA : Udp.port_overlaps mem s₂.udp.udp ⟨none, portA, none⟩ = ok false := by
    simpa [free] using owned_udp_two_rows_wildcard_overlap s₂.udp x x portA rows₂ free (.inr free)
  have apartB : Udp.port_overlaps mem first.udp ⟨none, portB, none⟩ = ok false := by
    simpa [openRow, distinctPorts] using owned_udp_two_rows_wildcard_overlap
      first (openRow x portA) x portB firstValues free (.inl ⟨rfl, rfl⟩)
  have bindA := bind_owned s₂ a portA first (bind_at s₂.udp a 0#usize x portA
    ((lookup_frame _ _ a rfl).trans lookupA) (by rw [rows₂]; rfl) free emptyTx synced.source4 synced.source6 nonzeroA apartA)
  have bindB := bind_owned s₃ b portB second (bind_at first b 1#usize x portB
    ((lookup_frame _ _ b rfl).trans lookupB) (by rw [firstValues]; rfl) free emptyTx synced.source4 synced.source6
    nonzeroB apartB)
  -- the send
  let e := { sockets.UdpEntry.EMPTY with tag := a.tag, generation := 1#u32, state := sockets.Use.Named }
  have firstEntry : s₄.udp.entries.slice.val[0]? = some e := by
    change entries₂.slice.val[0]? = _
    rw [adds.secondEntries]
    rfl
  let outbound := Entry.Outbound portA .Held 0#u8 e.hop_limit e.df_mode
  obtain ⟨q', at', meta', pay', push, pushed⟩ := push_empty x.tx
    (owned_udp_empty_queue_view x.tx emptyTx txStart txTail metaSize paySize)
    paySize (.V4 ip) portB outbound data fits
  have notDo : e.df_mode ≠ .Do := by
    change sockets.UdpEntry.EMPTY.df_mode ≠ .Do
    unfold sockets.UdpEntry.EMPTY
    nofun
  have send := fun (RS MS : Std.Usize) (st : fictionet_stack.Stack RS MS) (hSrc : st.sources.1 ≠ 0#u32) =>
    send_owned s₄ a data _ _ (send_first s₄.udp a (openRow x portA) e data ip portB q'
      ((lookup_frame _ _ a rfl).trans lookupA) firstEntry
      (by change second.udp.rows.slice.val[0]? = _; rw [secondValues]; rfl)
      nonzeroA nonzeroB rfl rfl remoteValid notDo synced.payload4 (by omega) push st hSrc)
  have keptEntries : alloc.vec.Vec.mk (s₄.udp.entries.slice.set_opt 0#usize
      (some { e with pending := { e.pending with len := core.num.Usize.MAX } })) = entries₂ := by
    apply vec_ext
    have noPending : e.pending.len = core.num.Usize.MAX := by
      unfold e sockets.UdpEntry.EMPTY sockets.udp.Pending.NONE
      rfl
    change (entries₂.slice.set_opt 0#usize _).val = _
    rw [Slice.set_opt_val_eq, CodecMeaning.set_opt_some, adds.secondEntries, ← noPending]
    rfl
  obtain ⟨read, readRun, octets⟩ :=
    UdpQueue.front_run_view metaRead metaWrite payloadRead payloadWrite pushed.view
  refine ⟨s₁, s₂, s₃, s₄, _, a, b, { openRow x portA with tx := q' }, openRow x portB, _, meta', pay',
    addA, addB, distinct, bindA, bindB, send, ?_, rfl, rfl, pushed.view, rfl, rfl, rfl, rfl,
    ?_, pushed.reads, emptyRx, emptyRx, emptyTx, keptEntries, rfl, rfl⟩
  · change (second.udp.rows.slice.set_opt 0#usize (some _)).val = _
    rw [Slice.set_opt_val_eq, CodecMeaning.set_opt_some, secondValues]
    rfl
  · change outbound = _
    unfold outbound e sockets.UdpEntry.EMPTY
    rfl

/-- Two successful adds on a settled set with unused UDP storage: the native
scan of each, and the occupied table before, between and after them, with two
physical rows throughout. -/
theorem routed_settled_udp_adds_occupied {ss s₁ s₂ : AppVecSockets} {a b : sockets.UdpHandle}
    (unused : RoutedUnusedUdp ss)
    (first : sockets.SocketSet.add_udp vecTcpSocketsMemory (vecUdpSocketsMemory .Off) ss = ok (.Ok a, s₁))
    (second : sockets.SocketSet.add_udp vecTcpSocketsMemory (vecUdpSocketsMemory .Off) s₁ = ok (.Ok b, s₂)) :
    UdpSocketOccupiedTable (vecUdpSocketsMemory .Off) ss.udp 2#usize ∧
    UdpAddScan (vecUdpSocketsMemory .Off) 2#usize ss.udp 0#usize (.Ok a) s₁.udp ∧
    UdpSocketOccupiedTable (vecUdpSocketsMemory .Off) s₁.udp 2#usize ∧
    UdpAddScan (vecUdpSocketsMemory .Off) 2#usize s₁.udp 0#usize (.Ok b) s₂.udp ∧
    UdpSocketOccupiedTable (vecUdpSocketsMemory .Off) s₂.udp 2#usize := by
  obtain ⟨x, rows, _, _, emptyTx, _⟩ := unused.rows
  have table := owned_udp_unused_occupied ss.udp (owned_udp_layer_two_rows ss.udp.udp x x rows)
    unused.count unused.entries (by
      intro r member
      rw [rows] at member
      have same : r = x := by simpa using member
      rw [same, emptyTx])
  exact ⟨table, socketSet_two_udp_adds_occupied (vecUdpStorageLaws .Off).rows (vecUdpEntriesLawful .Off)
    table first second⟩

#print axioms routed_settled_udp_send
#print axioms routed_settled_udp_adds_occupied

end StackGlue.Poll
