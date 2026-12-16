import StackProofs.Top.Glue.PollUdpColdWildcardManyState
import StackProofs.Top.Glue.PollUdpColdWildcardAppendReady
import StackProofs.Top.Glue.PollUdpRetainedBundleSendCore

/-! # One more ordinary ready packet next to any number of queued cold wildcards: the table

- `ColdWildcardManyReadyAppend`: the chosen row's native FIFO before and after;
- `ColdWildcardManyTxQueue.append_ready`: that FIFO step on any queue view;
- `ColdWildcardManyBody.append_ready`: the whole table after the row's transmit
  queue is written and one ready packet is recorded on it, with the same tracked
  wildcards and the same pending local refusal;
- `ColdWildcardManyBody.with_ups`: the table reads the history only through the
  port of each handle. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManyAppendReadyBody

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsManyReady (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The chosen row's native FIFO around one accepted ordinary ready send. The
tracked wildcards are the same list before and after: each keeps its index, its
entry, and its octets, and the new entry `m` is the last one. -/
structure ColdWildcardManyReadyAppend (mem : memory.Memory UM U P Rows Addr)
    (c : Cfg) (ports boots : List Udp.Host.ReceivePort)
    (tracked : List ColdWildcardTracked) (slot : Usize) (tx tx' : Queue U P)
    (pending : List Udp.Host.PendingSend) (packet : Udp.Host.PendingSend) (data : List U8)
    (es : List Meta) (met met' : Slice Meta) (pay pay' : Slice U8) (m : Meta) : Prop where
  before : ColdWildcardManyTxQueue mem c ports boots tracked slot tx pending es met pay
  after : ColdWildcardManyTxQueue mem c ports boots tracked slot tx' (pending ++ [packet])
    (es ++ [m]) met' pay'
  /-- Every wildcard tracked on the row is before the new entry. -/
  earlier : ∀ t ∈ tracked, t.occ.slot = slot → t.pos < es.length
  /-- Every older entry, wildcard or ordinary, reads the same octets. -/
  keeps : ∀ e ∈ es, octetsOf pay'.val e = octetsOf pay.val e
  reads : octetsOf pay'.val m = data

/-- The index of a wildcard tracked on the row is inside the row's FIFO. -/
theorem ColdWildcardManyTxQueue.tracked_lt {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {ports boots : List Udp.Host.ReceivePort} {tracked : List ColdWildcardTracked} {i : Usize}
    {q : Queue U P} {pending : List Udp.Host.PendingSend} {es : List Meta} {met : Slice Meta}
    {pay : Slice U8}
    (queue : ColdWildcardManyTxQueue mem c ports boots tracked i q pending es met pay) :
    ∀ t ∈ tracked, t.occ.slot = i → t.pos < es.length := fun t ht hSlot =>
  let ⟨_, _, hGet, _⟩ := queue.wildcards t ht hSlot
  (List.getElem?_eq_some_iff.mp hGet).1

/-- One ordinary entry more at the end of a row's queue. -/
theorem ColdWildcardManyTxQueue.append_ready {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {ports boots : List Udp.Host.ReceivePort} {tracked : List ColdWildcardTracked} {i : Usize}
    {q q' : Queue U P} {pending : List Udp.Host.PendingSend} {packet : Udp.Host.PendingSend}
    {data : List U8} {es : List Meta} {met met' : Slice Meta} {pay pay' : Slice U8} {m : Meta}
    (before : ColdWildcardManyTxQueue mem c ports boots tracked i q pending es met pay)
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst q' (es ++ [m]) met' pay')
    (payLength : pay'.length = pay.length)
    (keeps : ∀ e ∈ es, octetsOf pay'.val e = octetsOf pay.val e)
    (reads : octetsOf pay'.val m = data)
    (sent : RetainedSendOf c ports boots pay'.val m packet) :
    ColdWildcardManyReadyAppend mem c ports boots tracked i q q' pending packet data
      es met met' pay pay' m := by
  have earlier := before.tracked_lt
  refine ⟨before, ⟨view, payLength ▸ before.cap, fun t ht hSlot => ?_, ?_⟩, earlier, keeps, reads⟩
  · obtain ⟨w, check, hGet, hCheck, hEntry⟩ := before.wildcards t ht hSlot
    obtain ⟨hLt, hEq⟩ := List.getElem?_eq_some_iff.mp hGet
    exact ⟨w, check, by rw [List.getElem?_append_left hLt]; exact hGet, hCheck,
      { hEntry with octetsEq := (keeps w (hEq ▸ List.getElem_mem hLt)).trans hEntry.octetsEq }⟩
  · have hNew : coldWildcardOrdinaryFrom tracked i (0 + es.length) [m] = [m] :=
      coldWildcardOrdinaryFrom_untracked fun j lo _ => by
        rw [Bool.eq_false_iff, Ne, coldWildcardAt_iff]
        rintro ⟨t, ht, hSlot, rfl⟩
        have := earlier t ht hSlot
        omega
    rw [coldWildcardOrdinaryFrom_append, hNew]
    refine forall₂_append ?_ (.cons sent .nil)
    obtain ⟨hLen, hGet⟩ := List.forall₂_iff_get.mp before.ordinary
    exact List.forall₂_iff_get.mpr ⟨hLen, fun k h₁ h₂ =>
      (hGet k h₁ h₂).with_pay (keeps _ (mem_of_coldWildcardOrdinaryFrom (List.get_mem _ _)))⟩

/-- `ColdWildcardManyBody` reads the history only through the port of each handle. -/
theorem ColdWildcardManyBody.with_ups {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {s : UdpState} {q : Udp.Host.RunWithResolution} {ups ups' : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : ColdWildcardManyBody mem c s q ups n tagged tracked refusal)
    (hSame : ∀ i : Usize, handlePort ups' i = handlePort ups i) :
    ColdWildcardManyBody mem c s q ups' n tagged tracked refusal :=
  { b with
    far := fun i hi => (hSame i).trans (b.far i hi)
    emptyRow := fun i hi hRow =>
      let old := b.emptyRow i hi hRow
      ⟨old.1, (hSame i).trans old.2⟩
    fifo := fun i sock hi hRow =>
      let old := b.fifo i sock hi hRow
      { old with handle := (hSame i).trans old.handle } }

/-- Frame for a step that writes one row's transmit queue and records one ready
ordinary packet last on that row. It states only the row's queue; the tracked
wildcards, the pending local refusal, and everything else come from `b`. -/
theorem ColdWildcardManyBody.append_ready {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {slot : Usize} {row : Socket U P} {tx' : Queue U P} {rows' : Rows}
    {packet : Udp.Host.PendingSend} {data : List U8}
    {es : List Meta} {met met' : Slice Meta} {pay pay' : Slice U8} {m : Meta}
    (b : ColdWildcardManyBody mem c s q ups n tagged tracked refusal)
    (slotLt : slot.val < n.val) (hRow : (uRowsManyReady mem).row s.rows slot = ok (some row))
    (hCount : (uRowsManyReady mem).count rows' = (uRowsManyReady mem).count s.rows)
    (hAt : (uRowsManyReady mem).row rows' slot = ok (some { row with tx := tx' }))
    (hOther : ∀ j, j ≠ slot → (uRowsManyReady mem).row rows' j = (uRowsManyReady mem).row s.rows j)
    (hReady : packet.resolution = .ready)
    (append : ColdWildcardManyReadyAppend mem c q.udp.host.ports q.udp.host.bootstrap tracked slot
      row.tx tx' (pendingAtRow slot tagged) packet data es met met' pay pay' m) :
    ColdWildcardManyBody mem c { s with rows := rows' }
      { udp := { q.udp with sending := q.udp.sending ++ [packet.taken] }, pending := q.pending ++ [packet] }
      ups n (tagged ++ [(slot, packet)]) tracked refusal := by
  let row' : Socket U P := { row with tx := tx' }
  have hRows : ∀ i, (uRowsManyReady mem).row rows' i =
      if i = slot then ok (some row') else (uRowsManyReady mem).row s.rows i := fun i => by
    by_cases h : i = slot
    · subst h; simpa using hAt
    · simpa [h] using hOther i h
  -- A row read back is the written one or an old one.
  have hCases : ∀ {i sock}, (uRowsManyReady mem).row rows' i = ok (some sock) →
      (i = slot ∧ sock = row') ∨ (i ≠ slot ∧ (uRowsManyReady mem).row s.rows i = ok (some sock)) := by
    intro i sock hR
    rw [hRows] at hR
    by_cases h : i = slot
    · rw [ite_eq_left h] at hR; exact Or.inl ⟨h, (Option.some.inj (Library.ok_inj hR)).symm⟩
    · rw [ite_eq_right h] at hR; exact Or.inr ⟨h, hR⟩
  have hLive : ∀ {i}, (∃ sock, (uRowsManyReady mem).row s.rows i = ok (some sock)) →
      ∃ sock, (uRowsManyReady mem).row rows' i = ok (some sock) := by
    intro i old
    rw [hRows]; split
    · exact ⟨_, rfl⟩
    · exact old
  have hPend := fun i => pendingAtRow_append_one i slot tagged packet
  have hHead : ∀ {i p}, (pendingAtRow i tagged).head? = some p →
      (pendingAtRow i (tagged ++ [(slot, packet)])).head? = some p := by
    intro i p hp
    rw [hPend]
    split
    · rw [List.head?_append, hp]; rfl
    · exact hp
  have hAgrees : (q.pending ++ [packet]).map Udp.Host.PendingSend.taken =
      q.udp.sending ++ [packet.taken] := by
    rw [List.map_append, show q.pending.map _ = _ from b.agrees]; rfl
  have hMap : (tagged ++ [(slot, packet)]).map Prod.snd = q.pending ++ [packet] := by
    rw [List.map_append, b.queueMap]; rfl
  have hTags : ∀ e ∈ tagged ++ [(slot, packet)], e.1.val < n.val ∧
      ∃ sock, (uRowsManyReady mem).row rows' e.1 = ok (some sock) := by
    intro e he
    rcases List.mem_append.mp he with old | new
    · exact ⟨(b.tagPresent e old).1, hLive (b.tagPresent e old).2⟩
    · obtain rfl := List.mem_singleton.mp new
      exact ⟨slotLt, _, hAt⟩
  have hCount' : (uRowsManyReady mem).count rows' = ok n := hCount.trans b.count
  refine
    { b with
      count := hCount'
      slots := (udpSlotCount_replace (uRowsManyReady mem) b.count hCount' fun i _ => by
        rw [hRows]; split
        · rename_i h; subst h; exact ⟨fun _ => ⟨row, hRow⟩, fun _ => ⟨_, rfl⟩⟩
        · exact Iff.rfl).trans b.slots
      ports := fun p => ?_
      apart := fun i j si sj hi hj hRi hRj hPi hPj hNe => ?_
      report := ?_
      perm := by
        have h := flatMap_filterMap_perm_map (n := n) (fun e he => (hTags e he).1)
        rwa [hMap, hAgrees] at h
      boot := boot_replace b.boot rfl slot row row' hRow hRows rfl rfl rfl rfl
      agrees := hAgrees
      queueMap := hMap
      present := fun t ht => ⟨(b.present t ht).1, hLive (b.present t ht).2⟩
      heads := fun i sock hi hR hLen => ?_
      emptyRow := fun i hi hR => ?_
      fifo := fun i sock hi hR => ?_
      tailsReady := fun i p hp => ?_
      tagPresent := hTags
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
  · rcases hCases hR with ⟨rfl, rfl⟩ | ⟨_, old⟩
    · change if coldWildcardAt tracked i 0 then row.wait_v6 = .None
        else ∃ p, (pendingAtRow i (tagged ++ [(i, packet)])).head? = some p ∧
          HeadResolution row.wait_v6 p.resolution
      by_cases empty : row.tx.len = 0#usize
      · -- An empty queue tracks no wildcard, so the new packet is the head.
        have hNil : es = [] := List.eq_nil_of_length_eq_zero (by
          have := append.before.view.len; rw [empty] at this; exact this.symm)
        have hWait := b.emptyReady i row hi hRow empty
        split
        · exact hWait
        · have hOld : pendingAtRow i tagged = [] := by
            have h := append.before.ordinary
            rw [hNil] at h
            exact List.forall₂_nil_left_iff.mp h
          refine ⟨packet, by rw [hPend, ite_eq_left rfl, hOld]; rfl, ?_⟩
          rw [hWait, hReady]
          exact .ready
      · have old := b.heads i row hi hRow empty
        split at old
        · rename_i hTop; rw [ite_eq_left hTop]; exact old
        · rename_i hTop
          rw [ite_eq_right hTop]
          obtain ⟨p, hp, status⟩ := old
          exact ⟨p, hHead hp, status⟩
    · have prior := b.heads i sock hi old hLen
      split at prior
      · rename_i hTop; rw [ite_eq_left hTop]; exact prior
      · rename_i hTop
        rw [ite_eq_right hTop]
        obtain ⟨p, hp, status⟩ := prior
        exact ⟨p, hHead hp, status⟩
  · rw [hRows] at hR
    by_cases h : i = slot
    · rw [ite_eq_left h] at hR; cases Library.ok_inj hR
    · rw [ite_eq_right h] at hR
      rw [hPend, ite_eq_right h]
      exact b.emptyRow i hi hR
  · rw [hPend]
    rcases hCases hR with ⟨rfl, rfl⟩ | ⟨h, old⟩
    · rw [ite_eq_left rfl]
      have prior := b.fifo i row hi hRow
      exact ⟨prior.handle, RxQueue.socket prior.rx rfl rfl rfl rfl, ⟨_, _, _, append.after⟩⟩
    · rw [ite_eq_right h]
      have prior := b.fifo i sock hi old
      exact ⟨prior.handle, prior.rx, prior.tx⟩
  · rw [hPend] at hp
    by_cases chosen : i = slot
    · rw [ite_eq_left chosen, List.drop_append] at hp
      rcases List.mem_append.mp hp with old | new
      · exact b.tailsReady i p old
      · obtain rfl := List.mem_singleton.mp (List.mem_of_mem_drop new)
        exact hReady
    · rw [ite_eq_right chosen] at hp
      exact b.tailsReady i p hp
  · rcases hCases hR with ⟨rfl, rfl⟩ | ⟨_, old⟩
    · have := append.after.view.len
      rw [show tx'.len = 0#usize from hLen] at this
      simp at this
    · exact b.emptyReady i sock hi old hLen

end ColdWildcardManyAppendReadyBody

#print axioms ColdWildcardManyTxQueue.append_ready
#print axioms ColdWildcardManyBody.with_ups
#print axioms ColdWildcardManyBody.append_ready

end StackGlue.Poll
