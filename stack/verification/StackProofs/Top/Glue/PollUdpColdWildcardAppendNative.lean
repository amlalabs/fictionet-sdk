import StackProofs.Top.Glue.PollUdpSendLimits
import StackProofs.Top.Glue.PollUdpColdWildcardState
import StackProofs.Top.Glue.PollActiveUdpSocketRetainedOps

/-! # Ordinary ready UDP send behind a queued cold wildcard: the native queue

A successful public `UdpSockets.send_slice` of an ordinary packet (one that
satisfies `RetainedSendOf` at the queue's current configuration) while one cold
wildcard is still queued:
- `UdpReadySendInput` names the native reads of the call before it runs: the
  row, its table entry, and the source `ends_of` selects;
- `UdpReadySendWriteback` is what the call leaves on the returned sockets;
- `ColdWildcardReadyAppend` is the FIFO result on the chosen row, either the
  wildcard's own row (`esBefore ++ [m] ++ esAfter ++ [newMeta]`) or another one.

The packet's witness is stated before the call, on the caller's octets with the
run at offset zero (`OrdinaryReadySend`): the place in the ring is the queue's
choice and no field of `RetainedSendOf` reads it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

/-- `RetainedSendOf` reads an entry's addresses, port, length, tag, and octets,
and not the offset of its run. -/
theorem RetainedSendOf.at_run {c : Cfg} {ports boots : List Udp.Host.ReceivePort}
    {pay pay' : List U8} {m m' : Meta} {ps : Udp.Host.PendingSend}
    (h : RetainedSendOf c ports boots pay m ps)
    (hLocal : m'.local = m.local) (hRemote : m'.remote = m.remote) (hPort : m'.port = m.port)
    (hLen : m'.len = m.len) (hEntry : m'.entry = m.entry)
    (hOct : octetsOf pay' m' = octetsOf pay m) :
    RetainedSendOf c ports boots pay' m' ps := by
  obtain ⟨loc, rem, port, off, len, entry⟩ := m
  obtain ⟨loc', rem', port', off', len', entry'⟩ := m'
  dsimp only at hLocal hRemote hPort hLen hEntry
  subst hLocal hRemote hPort hLen hEntry
  obtain ⟨o, hEnt, hSp, hTos, hTtl, hDf, hKind⟩ := h.outbound
  refine
    { outbound := ⟨o, hEnt, hSp, hTos, hTtl, hDf, ?_⟩
      destination := h.destination
      dst_port := h.dst_port
      data := by rw [hOct]; exact h.data
      no_options := h.no_options
      reported := h.reported
      fits := h.fits
      ended := h.ended
      sameFamily := h.sameFamily
      accepted := ⟨h.accepted.reported, h.accepted.accepted, h.accepted.origin⟩ }
  rcases hKind with hb | hr | ⟨hH, hc, hRest⟩ | hW
  · exact Or.inl ⟨hb.unspecified, hb.acquiring, hb.v4, hb.zero, hb.boot_send, hb.asked⟩
  · exact Or.inr (Or.inl ⟨hr.revoked, ⟨hr.boot.unspecified, hr.boot.acquiring, hr.boot.v4,
      hr.boot.zero, hr.boot.boot_send, hr.boot.asked⟩⟩)
  · exact Or.inr (Or.inr (Or.inl
      ⟨hH, ⟨hc.specified, hc.not_revoked, hc.resolved, hc.held⟩, hRest⟩))
  · exact Or.inr (Or.inr (Or.inr hW))

section ReadySendNative

variable {UM UE U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- The entry `send_slice` queues for `data`, its run at `at'`. -/
def udpReadySendMeta (row : Socket U P) (to_ : sockets.udp.UdpTo) (entry : sockets.UdpEntry)
    (loc : addresses.Address) (sc : SourceCheck) (data : Slice U8) (at' : Usize) : Meta :=
  UdpBuild.queueMeta loc to_.remote.address to_.remote.port at' (Slice.len data)
    (.Outbound row.port sc 0#u8 entry.hop_limit entry.df_mode)

/-- What `UdpSockets.send_slice` reads before it queues anything. -/
structure UdpReadySendInput (udp : sockets.UdpMemory UM UE U P Rows Addr) (us : UdpSocks)
    (handle : sockets.UdpHandle) (data : Slice U8) (to_ : sockets.udp.UdpTo)
    (slot : Usize) (row : Socket U P) (entry : sockets.UdpEntry)
    (loc : addresses.Address) (sc : SourceCheck) : Prop where
  rowOf : sockets.udp.UdpSockets.row_of udp us handle = ok (.Ok slot)
  rowAt : (udpRowsOf udp).row us.udp.rows slot = ok (some row)
  entryAt : ∃ es, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us.entries = ok es ∧
    es[slot]? = some entry
  source : sockets.udp_calls.ends_of
    (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
    (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst
    (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
    (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst
    row to_ (Slice.len data) (us.payload4_max, us.payload6_max) =
      ok (.Ok (loc, to_.remote.address, sc))

/-- The packet an ordinary send stands for, ready to go to IP. -/
structure OrdinaryReadySend (c : Cfg) (ports boots : List Udp.Host.ReceivePort)
    (row : Socket U P) (to_ : sockets.udp.UdpTo) (entry : sockets.UdpEntry)
    (loc : addresses.Address) (sc : SourceCheck) (data : Slice U8)
    (packet : Udp.Host.PendingSend) : Prop where
  sendOf : RetainedSendOf c ports boots data.val
    (udpReadySendMeta row to_ entry loc sc data 0#usize) packet
  resolution : packet.resolution = .ready

/-- What a successful `UdpSockets.send_slice` leaves: `row`'s transmit queue is
`tx'`, every other row and every other UDP field is as it was, and the entry
holds no reserved datagram. -/
structure UdpReadySendWriteback (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (us us' : UdpSocks) (data : Slice U8) (to_ : sockets.udp.UdpTo)
    (slot : Usize) (row : Socket U P) (entry : sockets.UdpEntry)
    (loc : addresses.Address) (sc : SourceCheck) (tx' : Queue U P) : Prop where
  table : UdpSocketTableInv udp us'
  push : Queue.push
    (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
    (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst
    (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
    (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst
    row.tx loc to_.remote.address to_.remote.port
    (.Outbound row.port sc 0#u8 entry.hop_limit entry.df_mode) data = ok (true, tx')
  udpFrame : us'.udp = { us.udp with rows := us'.udp.rows }
  socketCount : us'.count = us.count
  rowCount : (udpRowsOf udp).count us'.udp.rows = (udpRowsOf udp).count us.udp.rows
  rowAt : (udpRowsOf udp).row us'.udp.rows slot = ok (some { row with tx := tx' })
  rowOther : ∀ j, j ≠ slot → (udpRowsOf udp).row us'.udp.rows j = (udpRowsOf udp).row us.udp.rows j
  pendingClear : ∃ es' e', udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us'.entries = ok es' ∧
    es'[slot]? = some e' ∧ e'.pending.len = core.num.Usize.MAX

/-- Every successful `send_slice` has its native reads, its accepted push, and
the writeback of the chosen row alone. -/
private theorem send_slice_ok_run
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {us us' : UdpSocks} {handle : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (hSend : sockets.udp_calls.UdpSockets.send_slice udp us st handle data to_ = ok (.Ok (), us')) :
    ∃ slot row entry loc sc tx', UdpReadySendInput udp us handle data to_ slot row entry loc sc ∧
      Queue.push
        (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
        (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst
        row.tx loc to_.remote.address to_.remote.port
        (.Outbound row.port sc 0#u8 entry.hop_limit entry.df_mode) data = ok (true, tx') ∧
      us'.udp = { us.udp with rows := us'.udp.rows } ∧
      (udpRowsOf udp).row us'.udp.rows slot = ok (some { row with tx := tx' }) := by
  unfold sockets.udp_calls.UdpSockets.send_slice at hSend
  obtain ⟨r, hRowOf, hSend⟩ := Library.bind_ok_inv hSend
  cases r with
  | Err _ => cases (Prod.mk.inj (Library.ok_inj hSend)).1
  | Ok slot =>
    dsimp only at hSend
    obtain ⟨es, eBack, hRef, hMut, _⟩ := entriesLaw us.entries
    rw [hMut, Std.bind_ok] at hSend
    simp only [core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair] at hSend
    cases hGet : es[slot]? with
    | none => rw [hGet] at hSend; cases (Prod.mk.inj (Library.ok_inj hSend)).1
    | some entry =>
      rw [hGet] at hSend; dsimp only at hSend
      obtain ⟨oRow, rowBack, hRead, hRowMut⟩ := storage.rows.1 us.udp.rows slot
      obtain ⟨limits, limitsAt, hSend⟩ := Library.bind_ok_inv hSend
      simp only [hRowMut, Std.bind_ok, uncurry_apply_pair] at hSend
      cases oRow with
      | none => cases (Prod.mk.inj (Library.ok_inj hSend)).1
      | some row =>
        obtain ⟨r1, hEnds, hSend⟩ := Library.bind_ok_inv hSend
        cases r1 with
        | Err _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hSend
          obtain ⟨_, hFr, hSend⟩ := Library.bind_ok_inv hSend
          unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hFr
          obtain ⟨_, _, hFr⟩ := Library.bind_ok_inv hFr
          obtain rfl := Library.ok_inj hFr
          cases (Prod.mk.inj (Library.ok_inj hSend)).1
        | Ok ends =>
          have hEnds := udpSendEnds_taken (udpSendEnds_of (table := us) limitsAt hEnds)
          obtain ⟨loc, rem, sc⟩ := ends
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hSend
          obtain ⟨c, _, hSend⟩ := Library.bind_ok_inv hSend
          split at hSend
          rotate_left
          obtain ⟨u, _, hSend⟩ := Library.bind_ok_inv hSend
          split at hSend
          · cases (Prod.mk.inj (Library.ok_inj hSend)).1
          all_goals
            obtain ⟨⟨b, tx'⟩, hPush, hSend⟩ := Library.bind_ok_inv hSend
            simp only [uncurry_apply_pair] at hSend
            cases b with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hSend
              cases (Prod.mk.inj (Library.ok_inj hSend)).1
            | true =>
              simp only [↓reduceIte] at hSend
              obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hSend)
              obtain ⟨_, _, rfl, _⟩ := ends_of_classify (udp := udp) hEnds
              exact ⟨slot, row, entry, loc, sc, tx', ⟨hRowOf, hRead, ⟨es, hRef, hGet⟩, hEnds⟩,
                hPush, rfl,
                by simpa using (storage.rows.2.1 us.udp.rows slot row rowBack hRowMut
                  { row with tx := tx' }).2 slot⟩

/-- Every successful public `send_slice` has native reads `UdpReadySendInput`. -/
theorem udpReadySendInput_of_send_slice
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {us us' : UdpSocks} {handle : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (hSend : sockets.udp_calls.UdpSockets.send_slice udp us st handle data to_ = ok (.Ok (), us')) :
    ∃ slot row entry loc sc, UdpReadySendInput udp us handle data to_ slot row entry loc sc := by
  obtain ⟨slot, row, entry, loc, sc, _, input, _⟩ := send_slice_ok_run storage entriesLaw hSend
  exact ⟨slot, row, entry, loc, sc, input⟩

/-- The writeback of a successful public `send_slice` at its native reads. -/
theorem udpSockets_send_slice_ready_writeback
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {us us' : UdpSocks} {handle : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {slot : Usize} {row : Socket U P} {entry : sockets.UdpEntry}
    {loc : addresses.Address} {sc : SourceCheck}
    (inv : UdpSocketTableInv udp us) (hNz : handle.tag ≠ 0#u64)
    (input : UdpReadySendInput udp us handle data to_ slot row entry loc sc)
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (hSend : sockets.udp_calls.UdpSockets.send_slice udp us st handle data to_ = ok (.Ok (), us')) :
    ∃ tx', UdpReadySendWriteback udp us us' data to_ slot row entry loc sc tx' := by
  obtain ⟨table, socketCount, _, _, clear, slot₁, _, _, _, _, _, _, hRowOf₁, _, _, rowCount, rowOther, _⟩ :=
    udpSockets_send_slice_retained_outcome storage entriesLaw inv hNz hSend
  obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (hRowOf₁.symm.trans input.rowOf))
  obtain ⟨slot₂, row₂, entry₂, loc₂, sc₂, tx', input₂, push, udpFrame, rowAt⟩ :=
    send_slice_ok_run storage entriesLaw hSend
  obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (input₂.rowOf.symm.trans input.rowOf))
  obtain rfl := Option.some.inj (Library.ok_inj (input₂.rowAt.symm.trans input.rowAt))
  obtain ⟨es, hRef, hGet⟩ := input.entryAt
  obtain ⟨es₂, hRef₂, hGet₂⟩ := input₂.entryAt
  obtain rfl := Library.ok_inj (hRef₂.symm.trans hRef)
  obtain rfl := Option.some.inj (hGet₂.symm.trans hGet)
  have hEnds := core.result.Result.Ok.inj (Library.ok_inj (input₂.source.symm.trans input.source))
  obtain ⟨rfl, hTail⟩ := Prod.mk.inj hEnds
  obtain ⟨_, rfl⟩ := Prod.mk.inj hTail
  exact ⟨tx', table, push, udpFrame, socketCount, rowCount, rowAt, rowOther, clear _ input.rowOf⟩

/-- The accepted push appends exactly one entry to any queue view, with the
caller's octets; the packet's witness bounds its length. -/
theorem UdpReadySendWriteback.appended
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    {us us' : UdpSocks} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {slot : Usize} {row : Socket U P} {entry : sockets.UdpEntry}
    {loc : addresses.Address} {sc : SourceCheck} {tx' : Queue U P}
    {c : Cfg} {ports boots : List Udp.Host.ReceivePort} {packet : Udp.Host.PendingSend}
    {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (w : UdpReadySendWriteback udp us us' data to_ slot row entry loc sc tx')
    (ready : OrdinaryReadySend c ports boots row to_ entry loc sc data packet)
    (view : View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx es met pay) :
    ∃ at' met' pay',
      pay'.length = pay.length ∧
      View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst tx'
        (es ++ [udpReadySendMeta row to_ entry loc sc data at']) met' pay' ∧
      (∀ e ∈ es, octetsOf pay'.val e = octetsOf pay.val e) ∧
      octetsOf pay'.val (udpReadySendMeta row to_ entry loc sc data at') = data.val ∧
      RetainedSendOf c ports boots pay'.val (udpReadySendMeta row to_ entry loc sc data at') packet := by
  have hFits : data.length + 8 ≤ 65535 := by
    simpa [udpReadySendMeta, UdpBuild.queueMeta, Udp.maxLength] using ready.sendOf.fits
  obtain ⟨b, tx₂, out⟩ := push_tx_view _ _ _ _ (Lawful.of_chain storage.metas)
    (Lawful.of_chain storage.payload) view loc to_.remote.address to_.remote.port
    (.Outbound row.port sc 0#u8 entry.hop_limit entry.df_mode) data
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (out.call.symm.trans w.push))
  obtain ⟨at', met', pay', queued⟩ := out.queued rfl
  refine ⟨at', met', pay', queued.pay_len, queued.view, queued.keeps, queued.reads,
    ready.sendOf.at_run rfl rfl rfl rfl rfl (queued.reads.trans ?_)⟩
  simp [octetsOf, udpReadySendMeta, UdpBuild.queueMeta]

/-- The FIFO after an ordinary ready append behind the tracked cold wildcard,
on the wildcard's own row or on another one. -/
inductive ColdWildcardReadyAppend (mem : memory.Memory UM U P Rows Addr) (c : Cfg)
    (q : Udp.Host.Run) (ups : List Up') (rows rows' : Rows)
    (tagged : List (Usize × Udp.Host.PendingSend))
    (occ : ColdWildcardOccurrence) (pos : Nat) (check : SourceCheck)
    (slot : Usize) (tx tx' : Queue U P) (newMeta : Usize → Meta) (data : Slice U8)
    (packet : Udp.Host.PendingSend) : Prop where
  /-- The wildcard `m` keeps its place `pos`, its entry, and its octets; the new
  entry is the last one of the row. -/
  | wildcardRow (hSame : slot = occ.slot) (at' : Usize) (esBefore : List Meta) (m : Meta)
      (esAfter : List Meta) (met met' : Slice Meta) (pay pay' : Slice U8)
      (before : ColdWildcardTxQueue mem c q.host.ports q.host.bootstrap occ pos check tx
        (pendingAtRow slot tagged) esBefore m esAfter met pay)
      (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst tx'
        (esBefore ++ [m] ++ esAfter ++ [newMeta at']) met' pay')
      (after : ColdWildcardTxQueue mem c q.host.ports q.host.bootstrap occ pos check tx'
        (pendingAtRow slot tagged ++ [packet]) esBefore m (esAfter ++ [newMeta at']) met' pay')
      (keeps : ∀ e ∈ esBefore ++ [m] ++ esAfter, octetsOf pay'.val e = octetsOf pay.val e)
      (reads : octetsOf pay'.val (newMeta at') = data.val)
  /-- The chosen row gains the new entry, and the wildcard's row is as it was. -/
  | otherRow (different : slot ≠ occ.slot) (at' : Usize) (es : List Meta)
      (met met' : Slice Meta) (pay pay' : Slice U8) (wildcard : Socket U P)
      (before : RetainedTxQueue mem c q.host.ports q.host.bootstrap tx
        (pendingAtRow slot tagged) es met pay)
      (after : RetainedTxQueue mem c q.host.ports q.host.bootstrap tx'
        (pendingAtRow slot tagged ++ [packet]) (es ++ [newMeta at']) met' pay')
      (keeps : ∀ e ∈ es, octetsOf pay'.val e = octetsOf pay.val e)
      (reads : octetsOf pay'.val (newMeta at') = data.val)
      (rowBefore : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows occ.slot = ok (some wildcard))
      (rowAfter : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows' occ.slot = ok (some wildcard))
      (queued : ColdWildcardRow mem c q ups occ pos check wildcard (pendingAtRow occ.slot tagged))

/-- The entries of a queue keep their packets when their octets are kept. -/
private theorem sends_keep {c : Cfg} {ports boots : List Udp.Host.ReceivePort} {pay pay' : List U8}
    {es : List Meta} {pending : List Udp.Host.PendingSend}
    (h : List.Forall₂ (RetainedSendOf c ports boots pay) es pending)
    (keeps : ∀ e ∈ es, octetsOf pay' e = octetsOf pay e) :
    List.Forall₂ (RetainedSendOf c ports boots pay') es pending := by
  induction h with
  | nil => exact .nil
  | cons head _ ih =>
    exact .cons (head.at_run rfl rfl rfl rfl rfl (keeps _ List.mem_cons_self))
      (ih fun e he => keeps e (List.mem_cons_of_mem _ he))

/-- A wildcard still in its row's queue, unchecked or checked. -/
theorem ColdWildcardBody.queued_row {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {occ : ColdWildcardOccurrence} {pos : Nat}
    {phase : ColdWildcardPhase}
    (b : ColdWildcardBody mem c s q ups n tagged occ pos phase)
    (hPhase : phase = .unchecked ∨ phase = .syncedHeld) :
    ∃ check sock, phase.queuedCheck = some check ∧
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows occ.slot = ok (some sock) ∧
      ColdWildcardRow mem c q.udp ups occ pos check sock (pendingAtRow occ.slot tagged) := by
  obtain ⟨sock, hRow, hAt⟩ := b.fifoAtSlot
  rcases hPhase with rfl | rfl
  · exact ⟨_, sock, rfl, hRow, hAt⟩
  · exact ⟨_, sock, rfl, hRow, hAt.2⟩

/-- The FIFO result of an ordinary ready send, from the wildcard body alone. -/
theorem ColdWildcardBody.send_slice_ready_queue
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {us us' : UdpSocks} {handle : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {slot : Usize} {row : Socket U P} {entry : sockets.UdpEntry}
    {loc : addresses.Address} {sc : SourceCheck} {packet : Udp.Host.PendingSend}
    {c : Cfg} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {occ : ColdWildcardOccurrence} {pos : Nat}
    {phase : ColdWildcardPhase}
    (b : ColdWildcardBody (udpMemOf udp) c us.udp q ups n tagged occ pos phase)
    (hPhase : phase = .unchecked ∨ phase = .syncedHeld)
    (inv : UdpSocketTableInv udp us) (hNz : handle.tag ≠ 0#u64)
    (input : UdpReadySendInput udp us handle data to_ slot row entry loc sc)
    (ready : OrdinaryReadySend c q.udp.host.ports q.udp.host.bootstrap row to_ entry loc sc data packet)
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (hSend : sockets.udp_calls.UdpSockets.send_slice udp us st handle data to_ = ok (.Ok (), us')) :
    ∃ check tx', phase.queuedCheck = some check ∧ slot.val < n.val ∧
      UdpReadySendWriteback udp us us' data to_ slot row entry loc sc tx' ∧
      ColdWildcardReadyAppend (udpMemOf udp) c q.udp ups us.udp.rows us'.udp.rows tagged occ pos check
        slot row.tx tx' (udpReadySendMeta row to_ entry loc sc data) data packet := by
  obtain ⟨tx', w⟩ := udpSockets_send_slice_ready_writeback storage entriesLaw inv hNz input hSend
  obtain ⟨check, wildcard, hCheck, hWildcard, hAt⟩ := b.queued_row hPhase
  have slotLt : slot.val < n.val := by
    obtain ⟨n', _, _, hCount, _, _, hLt, _⟩ := (inv.row_of_nonzero_tag_iff hNz slot).mp input.rowOf
    obtain rfl := Library.ok_inj (hCount.symm.trans b.count)
    exact hLt
  refine ⟨check, tx', hCheck, slotLt, w, ?_⟩
  by_cases hSame : slot = occ.slot
  · subst hSame
    obtain rfl := Option.some.inj (Library.ok_inj (hWildcard.symm.trans input.rowAt))
    obtain ⟨esBefore, m, esAfter, met, pay, before⟩ := hAt.tx
    obtain ⟨at', met', pay', payLen, view, keeps, reads, sent⟩ := w.appended storage ready before.view
    refine .wildcardRow rfl at' esBefore m esAfter met met' pay pay' before view ?_ keeps reads
    refine
      { view := by simpa only [List.append_assoc] using view
        cap := payLen ▸ before.cap
        posEq := before.posEq
        ordinary := ?_
        entry := { before.entry with octetsEq := (keeps m (by simp)).trans before.entry.octetsEq } }
    rw [← List.append_assoc]
    refine List.rel_append (sends_keep before.ordinary fun e he => keeps e ?_) (.cons sent .nil)
    rcases List.mem_append.mp he with h | h <;> simp [h]
  · obtain ⟨es, met, pay, before⟩ := (b.fifoOther slot row slotLt hSame input.rowAt).tx
    obtain ⟨at', met', pay', payLen, view, keeps, reads, sent⟩ := w.appended storage ready before.view
    exact .otherRow hSame at' es met met' pay pay' wildcard before
      ⟨view, payLen ▸ before.cap, List.rel_append (sends_keep before.sends keeps) (.cons sent .nil)⟩
      keeps reads hWildcard ((w.rowOther occ.slot (Ne.symm hSame)).trans hWildcard) hAt

/-- A successful public `UdpSockets.send_slice` of an ordinary ready packet
while one cold wildcard is queued, unchecked or checked: the actual returned
sockets hold the packet's native entry last on the chosen row. On the
wildcard's row the queue is `esBefore ++ [m] ++ esAfter ++ [newMeta]` with the
wildcard at the same place; otherwise the wildcard's row is unchanged. -/
theorem coldWildcard_send_slice_ready_queue_of_run
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {us us' : UdpSocks} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {occ : ColdWildcardOccurrence} {pos : Nat} {phase : ColdWildcardPhase}
    {wcLog : List ColdWildcardEvent}
    {handle : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {slot : Usize} {row : Socket U P} {entry : sockets.UdpEntry}
    {loc : addresses.Address} {sc : SourceCheck} {packet : Udp.Host.PendingSend}
    (rel : ColdWildcardAdmissionRel (udpMemOf udp) c₀ facts₀ n us.udp l h occ pos phase wcLog)
    (hPhase : phase = .unchecked ∨ phase = .syncedHeld)
    (inv : UdpSocketTableInv udp us) (hNz : handle.tag ≠ 0#u64)
    (input : UdpReadySendInput udp us handle data to_ slot row entry loc sc)
    (ready : ∀ q tagged,
      ColdWildcardTableState (udpMemOf udp) c₀ facts₀ n us.udp l h q tagged occ pos phase wcLog →
      OrdinaryReadySend (cfgWithLive c₀ q.live) q.res.udp.host.ports q.res.udp.host.bootstrap
        row to_ entry loc sc data packet)
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (hSend : sockets.udp_calls.UdpSockets.send_slice udp us st handle data to_ = ok (.Ok (), us')) :
    ∃ q tagged check tx',
      ColdWildcardTableState (udpMemOf udp) c₀ facts₀ n us.udp l h q tagged occ pos phase wcLog ∧
      phase.queuedCheck = some check ∧ slot.val < n.val ∧
      UdpReadySendWriteback udp us us' data to_ slot row entry loc sc tx' ∧
      ColdWildcardReadyAppend (udpMemOf udp) (cfgWithLive c₀ q.live) q.res.udp
        (ups (projectUdpHistory h)) us.udp.rows us'.udp.rows tagged occ pos check
        slot row.tx tx' (udpReadySendMeta row to_ entry loc sc data) data packet := by
  obtain ⟨q, tagged, st⟩ := rel
  obtain ⟨check, tx', result⟩ := st.body.send_slice_ready_queue storage entriesLaw hPhase inv hNz input
    (ready q tagged st) hSend
  exact ⟨q, tagged, check, tx', st, result⟩

end ReadySendNative

#print axioms RetainedSendOf.at_run
#print axioms udpReadySendInput_of_send_slice
#print axioms udpSockets_send_slice_ready_writeback
#print axioms UdpReadySendWriteback.appended
#print axioms ColdWildcardBody.send_slice_ready_queue
#print axioms coldWildcard_send_slice_ready_queue_of_run

end StackGlue.Poll
