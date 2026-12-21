import StackProofs.Top.Glue.PollUdpColdWildcardManyState
import StackProofs.Top.Glue.PollUdpColdWildcardManyNative

/-! # One more queued cold UDP wildcard

`coldWildcardMany_of_send_slice`: a successful public `UdpSockets.send_slice` of
an unchecked wildcard, with any number of wildcards and ordinary packets already
queued, gives the many-wildcard state on the returned sockets with the new
occurrence last, at the old length of its row's native FIFO. The older
occurrences, the ordinary run, and the history stay as they were. Nothing asks
the handles, rows, or octets of two occurrences to differ. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManyAppend

variable {UM UE U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
private abbrev uRowsManyApp (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Frame for a step that writes one row's transmit queue and changes which
wildcards are tracked on that row, with the same ordinary packets. It states the
written row's queue, head, and tail; everything else comes from `b`. -/
theorem ColdWildcardManyBody.write_tx {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked tracked' : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {slot : Usize} {row : Socket U P} {tx' : Queue U P} {rows' : Rows}
    (b : ColdWildcardManyBody mem c s q ups n tagged tracked refusal)
    (slotLt : slot.val < n.val) (hRow : (uRowsManyApp mem).row s.rows slot = ok (some row))
    (hCount : (uRowsManyApp mem).count rows' = (uRowsManyApp mem).count s.rows)
    (hAt : (uRowsManyApp mem).row rows' slot = ok (some { row with tx := tx' }))
    (hOther : ∀ j, j ≠ slot → (uRowsManyApp mem).row rows' j = (uRowsManyApp mem).row s.rows j)
    (others : ∀ t : ColdWildcardTracked, t.occ.slot ≠ slot → (t ∈ tracked' ↔ t ∈ tracked))
    (ordered : tracked'.Pairwise fun a b => a.occ.slot = b.occ.slot → a.pos < b.pos)
    (queuedPhase : ∀ t ∈ tracked', t.occ.slot = slot → t.QueuedPhase c s.chosen s.send_error)
    (queue : ∃ es met pay, ColdWildcardManyTxQueue mem c q.udp.host.ports q.udp.host.bootstrap tracked'
      slot tx' (pendingAtRow slot tagged) es met pay)
    (head : if coldWildcardAt tracked' slot 0 then row.wait_v6 = .None
      else tx'.len ≠ 0#usize → ∃ packet, (pendingAtRow slot tagged).head? = some packet ∧
        HeadResolution row.wait_v6 packet.resolution)
    (emptyReady : tx'.len = 0#usize → row.wait_v6 = .None)
    (tails : ∀ packet ∈ (pendingAtRow slot tagged).drop (if coldWildcardAt tracked' slot 0 then 0 else 1),
      packet.resolution = .ready) :
    ColdWildcardManyBody mem c { s with rows := rows' } q ups n tagged tracked' refusal := by
  let row' : Socket U P := { row with tx := tx' }
  have hRows : ∀ i, (uRowsManyApp mem).row rows' i =
      if i = slot then ok (some row') else (uRowsManyApp mem).row s.rows i := fun i => by
    by_cases h : i = slot
    · subst h; simpa using hAt
    · simpa [h] using hOther i h
  -- A row read back is the written one or an old one.
  have hCases : ∀ {i sock}, (uRowsManyApp mem).row rows' i = ok (some sock) →
      (i = slot ∧ sock = row') ∨ (i ≠ slot ∧ (uRowsManyApp mem).row s.rows i = ok (some sock)) := by
    intro i sock hR
    rw [hRows] at hR
    by_cases h : i = slot
    · rw [ite_eq_left h] at hR; exact Or.inl ⟨h, (Option.some.inj (Library.ok_inj hR)).symm⟩
    · rw [ite_eq_right h] at hR; exact Or.inr ⟨h, hR⟩
  have hLive : ∀ {i}, (∃ sock, (uRowsManyApp mem).row s.rows i = ok (some sock)) →
      ∃ sock, (uRowsManyApp mem).row rows' i = ok (some sock) := by
    intro i old
    rw [hRows]; split
    · exact ⟨_, rfl⟩
    · exact old
  have sameAt : ∀ {i}, i ≠ slot → ∀ k, coldWildcardAt tracked' i k = coldWildcardAt tracked i k :=
    fun hi => coldWildcardAt_congr fun t ht => others t (ht ▸ hi)
  have hCount' : (uRowsManyApp mem).count rows' = ok n := hCount.trans b.count
  refine
    { b with
      count := hCount'
      slots := (udpSlotCount_replace (uRowsManyApp mem) b.count hCount' fun i _ => by
        rw [hRows]; split
        · rename_i h; subst h; exact ⟨fun _ => ⟨row, hRow⟩, fun _ => ⟨_, rfl⟩⟩
        · exact Iff.rfl).trans b.slots
      ports := fun p => ?_
      apart := fun i j si sj hi hj hRi hRj hPi hPj hNe => ?_
      report := ?_
      boot := boot_replace b.boot rfl slot row row' hRow hRows rfl rfl rfl rfl
      ordered := ordered
      queuedPhase := fun t ht => ?_
      present := fun t ht => ?_
      heads := fun i sock hi hR hLen => ?_
      emptyRow := fun i hi hR => ?_
      fifo := fun i sock hi hR => ?_
      tailsReady := fun i p hp => ?_
      tagPresent := fun e he => ⟨(b.tagPresent e he).1, hLive (b.tagPresent e he).2⟩
      emptyReady := fun i sock hi hR hLen => ?_ }
  · rw [b.ports p]
    constructor
    · rintro ⟨i, si, hb, rfl⟩
      by_cases h : i = slot
      · subst h
        obtain rfl := Option.some.inj (Library.ok_inj (hb.row.symm.trans hRow))
        exact ⟨i, row', ⟨hb.lt, hAt, hb.bound⟩, rfl⟩
      · exact ⟨i, si, { hb with row := (hOther i h).trans hb.row }, rfl⟩
    · rintro ⟨i, si, hb, rfl⟩
      rcases hCases hb.row with ⟨rfl, rfl⟩ | ⟨_, old⟩
      · exact ⟨i, row, ⟨hb.lt, hRow, hb.bound⟩, rfl⟩
      · exact ⟨i, si, { hb with row := old }, rfl⟩
  · rcases hCases hRi with ⟨rfl, rfl⟩ | ⟨_, oldI⟩ <;> rcases hCases hRj with ⟨hJ, rfl⟩ | ⟨_, oldJ⟩
    · exact (hNe hJ.symm).elim
    · exact b.apart i j row sj hi hj hRow oldJ hPi hPj hNe
    · subst hJ; exact b.apart i j si row hi hj oldI hRow hPi hPj hNe
    · exact b.apart i j si sj hi hj oldI oldJ hPi hPj hNe
  · cases refusal with
    | none => exact b.report
    | some r =>
      obtain ⟨err, errAt, errors, lt, live⟩ := b.report
      exact ⟨err, errAt, errors, lt, hLive live⟩
  · by_cases h : t.occ.slot = slot
    · exact queuedPhase t ht h
    · exact b.queuedPhase t ((others t h).mp ht)
  · by_cases h : t.occ.slot = slot
    · exact ⟨h ▸ slotLt, row', h ▸ hAt⟩
    · obtain ⟨lt, live⟩ := b.present t ((others t h).mp ht)
      exact ⟨lt, hLive live⟩
  · rcases hCases hR with ⟨rfl, rfl⟩ | ⟨h, old⟩
    · split
      · rename_i hTop; rwa [ite_eq_left hTop] at head
      · rename_i hTop; rw [ite_eq_right hTop] at head; exact head hLen
    · rw [sameAt h]; exact b.heads i sock hi old hLen
  · rw [hRows] at hR
    by_cases h : i = slot
    · rw [ite_eq_left h] at hR; cases Library.ok_inj hR
    · rw [ite_eq_right h] at hR; exact b.emptyRow i hi hR
  · rcases hCases hR with ⟨rfl, rfl⟩ | ⟨h, old⟩
    · have prior := b.fifo i row hi hRow
      exact ⟨prior.handle, RxQueue.socket prior.rx rfl rfl rfl rfl, queue⟩
    · obtain ⟨handle, rx, es, met, pay, tx⟩ := b.fifo i sock hi old
      refine ⟨handle, rx, es, met, pay, tx.view, tx.cap, fun t ht hSlot => ?_, ?_⟩
      · exact tx.wildcards t ((others t (hSlot ▸ h)).mp ht) hSlot
      · rw [coldWildcardOrdinaryFrom_congr fun j _ _ => sameAt h j]; exact tx.ordinary
  · by_cases h : i = slot
    · subst h; exact tails p hp
    · rw [sameAt h] at hp; exact b.tailsReady i p hp
  · rcases hCases hR with ⟨rfl, rfl⟩ | ⟨_, old⟩
    · exact emptyReady hLen
    · exact b.emptyReady i sock hi old hLen

/-- An accepted push of a wildcard on a row's queue: the older wildcards keep
their indexes and octets, the ordinary packets keep their order, and the new
wildcard is tracked at the old length. -/
theorem ColdWildcardManyTxQueue.append {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {ports boots : List Udp.Host.ReceivePort} {tracked : List ColdWildcardTracked}
    {q q' : Queue U P} {pending : List Udp.Host.PendingSend} {es : List Meta} {met met' : Slice Meta}
    {pay pay' : Slice U8} {occ : ColdWildcardOccurrence} {len at' : Usize}
    (before : ColdWildcardManyTxQueue mem c ports boots tracked occ.slot q pending es met pay)
    (added : ColdWildcardQueueAppend mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst occ len es pay q' at' met' pay') :
    ColdWildcardManyTxQueue mem c ports boots (tracked ++ [⟨occ, es.length, .unchecked⟩]) occ.slot q'
      pending (es ++ [occ.queuedMeta len at']) met' pay' := by
  refine ⟨added.view, added.payLength ▸ before.cap, fun t ht hSlot => ?_, ?_⟩
  · rcases List.mem_append.mp ht with old | new
    · obtain ⟨m, check, hGet, hCheck, hEntry⟩ := before.wildcards t old hSlot
      obtain ⟨hLt, hEq⟩ := List.getElem?_eq_some_iff.mp hGet
      exact ⟨m, check, by rw [List.getElem?_append_left hLt]; exact hGet, hCheck,
        { hEntry with octetsEq := (added.keeps m (hEq ▸ List.getElem_mem hLt)).trans hEntry.octetsEq }⟩
    · obtain rfl := List.mem_singleton.mp new
      exact ⟨_, .Unchecked, by simp, rfl, added.entry⟩
  · rw [coldWildcardOrdinaryFrom_append, coldWildcardOrdinaryFrom_tracked _ (by simp [coldWildcardAt]),
      List.append_nil, coldWildcardOrdinaryFrom_congr (tracked := tracked)]
    · have hKeep : ∀ e ∈ coldWildcardOrdinaryFrom tracked occ.slot 0 es,
          octetsOf pay'.val e = octetsOf pay.val e :=
        fun e he => added.keeps e (mem_of_coldWildcardOrdinaryFrom he)
      rw [List.forall₂_iff_get]
      obtain ⟨hLen, hGet⟩ := List.forall₂_iff_get.mp before.ordinary
      refine ⟨hLen, fun k h₁ h₂ => ?_⟩
      have sent := hGet k h₁ h₂
      exact { sent with data := by rw [hKeep _ (List.get_mem _ _)]; exact sent.data }
    · intro j _ hi
      have : es.length ≠ j := by omega
      simp [coldWildcardAt, this]

/-- The table after an accepted push of a wildcard on its row. -/
theorem ColdWildcardManyBody.append {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {row : Socket U P} {tx' : Queue U P} {rows' : Rows} {occ : ColdWildcardOccurrence}
    {es : List Meta} {met met' : Slice Meta} {pay pay' : Slice U8} {len at' : Usize}
    (b : ColdWildcardManyBody mem c s q ups n tagged tracked refusal)
    (slotLt : occ.slot.val < n.val) (hRow : (uRowsManyApp mem).row s.rows occ.slot = ok (some row))
    (hCount : (uRowsManyApp mem).count rows' = (uRowsManyApp mem).count s.rows)
    (hAt : (uRowsManyApp mem).row rows' occ.slot = ok (some { row with tx := tx' }))
    (hOther : ∀ j, j ≠ occ.slot → (uRowsManyApp mem).row rows' j = (uRowsManyApp mem).row s.rows j)
    (queue : ColdWildcardManyTxQueue mem c q.udp.host.ports q.udp.host.bootstrap tracked occ.slot row.tx
      (pendingAtRow occ.slot tagged) es met pay)
    (added : ColdWildcardQueueAppend mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst occ len es pay tx' at' met' pay') :
    ColdWildcardManyBody mem c { s with rows := rows' } q ups n tagged
      (tracked ++ [⟨occ, es.length, .unchecked⟩]) refusal := by
  have hBefore : ∀ t ∈ tracked, t.occ.slot = occ.slot → t.pos < es.length := fun t ht hSlot =>
    let ⟨_, _, hGet, _⟩ := queue.wildcards t ht hSlot
    (List.getElem?_eq_some_iff.mp hGet).1
  have hTop : coldWildcardAt (tracked ++ [⟨occ, es.length, .unchecked⟩]) occ.slot 0 =
      (coldWildcardAt tracked occ.slot 0 || decide (es.length = 0)) := by
    simp [coldWildcardAt]
  -- An empty queue holds no ordinary packet and has no waiter.
  have hEmpty : es.length = 0 → row.wait_v6 = .None ∧ pendingAtRow occ.slot tagged = [] := by
    intro h0
    obtain rfl := List.eq_nil_of_length_eq_zero h0
    exact ⟨b.emptyReady _ row slotLt hRow (UScalar.eq_of_val_eq queue.view.len),
      List.forall₂_nil_left_iff.mp queue.ordinary⟩
  have hOldHead : es.length ≠ 0 → _ := fun h0 => b.heads occ.slot row slotLt hRow fun hz =>
    h0 (by have := queue.view.len; rw [hz] at this; exact this.symm)
  refine b.write_tx slotLt hRow hCount hAt hOther (fun t ht => ?_) ?_ (fun t ht _ => ?_)
    ⟨_, _, _, queue.append added⟩ ?_ (fun h0 => ?_) fun packet hp => ?_
  · simp only [List.mem_append, List.mem_singleton, or_iff_left_iff_imp]
    rintro rfl; exact (ht rfl).elim
  · refine List.pairwise_append.mpr ⟨b.ordered, List.pairwise_singleton _ _, fun t ht t' ht' hSlot => ?_⟩
    obtain rfl := List.mem_singleton.mp ht'
    exact hBefore t ht hSlot
  · rcases List.mem_append.mp ht with old | new
    · exact b.queuedPhase t old
    · obtain rfl := List.mem_singleton.mp new; trivial
  · rw [hTop]
    by_cases h0 : es.length = 0
    · simpa [h0] using (hEmpty h0).1
    · have old := hOldHead h0
      split at old
      · rename_i hTracked; simpa [hTracked] using old
      · rename_i hTracked; simpa [hTracked, h0] using fun _ => old
  · have := added.view.len
    rw [h0] at this
    simp at this
  · rw [hTop] at hp
    by_cases h0 : es.length = 0
    · rw [(hEmpty h0).2] at hp; simp at hp
    · exact b.tailsReady occ.slot packet (by simpa [h0] using hp)

/-- The actual returned sockets of a successful wildcard `send_slice` keep the
many-wildcard state, with the occurrence the call queued tracked last. -/
theorem coldWildcardMany_of_send_slice
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {us us' : UdpSocks} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent}
    {handle : sockets.UdpHandle} {slot : Usize} {row : Socket U P}
    {data : Slice U8} {to_ : sockets.udp.UdpTo}
    (rel : ColdWildcardManyRel (udpMemOf udp) c₀ facts₀ n us.udp l h tracked refusal wcLog)
    (hRowOf : sockets.udp.UdpSockets.row_of udp us handle = ok (.Ok slot))
    (hRow : (udpRowsOf udp).row us.udp.rows slot = ok (some row))
    (hAddrNone : row.address = none)
    (hLocNone : to_.local = none)
    (hUnchecked : (∀ o, to_.remote.address = .V4 o → row.checked4 = .Unchecked) ∧
      (∀ o, to_.remote.address = .V6 o → row.checked6 = .Unchecked))
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (hSend : sockets.udp_calls.UdpSockets.send_slice udp us st handle data to_ = ok (.Ok (), us')) :
    ∃ entry occ tx' es met pay at' met' pay',
      ColdWildcardSendReadback udp us us' handle data to_ slot row entry occ tx' ∧
      View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx es met pay ∧
      ColdWildcardQueueAppend (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst occ (Slice.len data) es pay tx'
        at' met' pay' ∧
      (∀ t ∈ tracked, t.occ.slot = slot → t.pos < es.length) ∧
      ColdWildcardManyRel (udpMemOf udp) c₀ facts₀ n us'.udp l h
        (tracked ++ [⟨occ, es.length, .unchecked⟩]) refusal
        (wcLog ++ [.enqueueUnchecked occ es.length]) := by
  obtain ⟨q, tagged, st⟩ := rel
  obtain ⟨entry, occ, tx', sent⟩ := coldWildcard_send_slice_readback storage entriesLaw hRowOf hRow
    hAddrNone hLocNone hUnchecked hSend
  have slotLt : slot.val < n.val := by
    by_contra hPast
    have absent := storage.rows.2.2.1 _ _ slot st.body.count (Nat.le_of_not_lt hPast)
    cases Library.ok_inj (absent.symm.trans hRow)
  obtain rfl := sent.occSlot
  obtain ⟨es, met, pay, queue⟩ := (st.body.fifo _ row slotLt hRow).tx
  obtain ⟨at', met', pay', added⟩ := coldWildcard_queue_push (Lawful.of_chain storage.metas)
    (Lawful.of_chain storage.payload) queue.view sent.payload sent.push
  have udpFrame : us'.udp = { us.udp with rows := us'.udp.rows } :=
    congrArg sockets.udp.UdpSockets.udp sent.socketsFrame
  refine ⟨entry, occ, tx', es, met, pay, at', met', pay', sent, queue.view, added,
    fun t ht hSlot => ?_, q, tagged, st.run, st.kept, ?_, ?_, st.slotSound⟩
  · obtain ⟨_, _, hGet, _⟩ := queue.wildcards t ht hSlot
    exact (List.getElem?_eq_some_iff.mp hGet).1
  · rw [udpFrame]; exact st.notUnfit
  · rw [udpFrame]
    exact st.body.append slotLt hRow sent.rowCount sent.rowAt sent.rowOther queue added

end ColdWildcardManyAppend

#print axioms ColdWildcardManyBody.write_tx
#print axioms ColdWildcardManyTxQueue.append
#print axioms ColdWildcardManyBody.append
#print axioms coldWildcardMany_of_send_slice

end StackGlue.Poll
