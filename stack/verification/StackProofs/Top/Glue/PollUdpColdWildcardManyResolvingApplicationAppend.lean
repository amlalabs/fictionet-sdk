import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingApplicationFrame
import StackProofs.Top.Glue.PollUdpColdWildcardManyAppend

/-! # One more entry at the end of a row while IPv6 lookups are active

- `ColdWildcardTracked.KeptAhead`: an older wildcard after the push;
- `ColdWildcardManyBody.append_checked`: a wildcard queued with any source check;
- `ColdWildcardResolvingHistory.At.wildcard_appended`: that step on the table
  without its lookups gives the history with them. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section Push

variable {M P : Type}
  {refM : core.convert.AsRef M (Slice Meta)} {mutM : core.convert.AsMut M (Slice Meta)}
  {refP : core.convert.AsRef P (Slice U8)} {mutP : core.convert.AsMut P (Slice U8)}

private theorem usize_add_ok_val_push {x y z : Usize} (h : x + y = ok z) : z.val = x.val + y.val := by
  change UScalar.add x y = ok z at h
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at h
  split_ifs at h
  · simp [Result.ofOption] at h; rw [← h]; simp
  · simp [Result.ofOption] at h

/-- An accepted push has room for its octets. -/
theorem queue_push_room
    {q q' : Queue M P} {es : List Meta} {met : Slice Meta} {pay data : Slice U8}
    {loc rem : addresses.Address} {port : U16} {entry : Entry}
    (v : View refM refP q es met pay)
    (hPush : Queue.push refM mutM refP mutP q loc rem port entry data = ok (true, q')) :
    data.length ≤ pay.length := by
  unfold Queue.push at hPush
  obtain ⟨⟨o, self1⟩, hRes, hRest⟩ := Library.bind_ok_inv hPush
  cases o with
  | none =>
    cases (Prod.mk.inj (Library.ok_inj hRest)).1
  | some at' =>
    unfold Queue.reserve at hRes
    obtain ⟨o', hPlace, hResTail⟩ := Library.bind_ok_inv hRes
    cases o' with
    | none =>
      cases (Prod.mk.inj (Library.ok_inj hResTail)).1
    | some at'' =>
      have hRun := (UdpEffect.queue_place_effect refM mutM refP mutP q (Slice.len data) (some at'')).mp hPlace
      cases hRun with
      | @mk actualMeta actualPayload _ hv hb =>
        obtain ⟨hPay, hMeta⟩ := hv
        have payloadEq := Library.ok_inj (hPay.symm.trans v.hpay)
        have metaEq := Library.ok_inj (hMeta.symm.trans v.hmeta)
        subst actualPayload
        subst actualMeta
        cases hb with
        | empty_fits _ _ hFits =>
          have hL : (Slice.len data).val ≤ (Slice.len pay).val := hFits
          simpa [Slice.len_val] using hL
        | @nonempty m _ _ hNe hIdx hDec =>
          have hAt0 : met.val[q.start.val]? = some m := by
            obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec (Slice.index_usize_spec met q.start v.start)
            have hEq := Library.ok_inj (hIdx.symm.trans hx)
            rw [List.getElem?_eq_getElem v.start]
            exact congrArg some (hEq.trans hxv).symm
          have hPos : 0 < es.length := by
            have := v.len
            have hNz : q.len.val ≠ 0 := fun hz => hNe (UScalar.eq_of_val_eq hz)
            omega
          have hSlot0 := v.slots 0 hPos
          rw [Nat.add_zero, Nat.mod_eq_of_lt v.start, hAt0, Option.some.injEq] at hSlot0
          have hBound : m.offset.val + m.len.val ≤ pay.length := by
            have hMem : run m ∈ es.map run := List.mem_map.mpr ⟨m, hSlot0 ▸ List.getElem_mem hPos, rfl⟩
            exact UdpRing.layout_bounds v.layout (run m) hMem
          cases hDec with
          | tail_ge_fits _ hAdd hFits =>
            have hEnd := usize_add_ok_val_push hAdd
            have hLe : _ ≤ (Slice.len pay).val := hFits
            rw [hEnd, Slice.len_val, Slice.len_val] at hLe
            omega
          | tail_ge_wrap _ _ _ hWrap =>
            have hW : (Slice.len data).val < m.offset.val := hWrap
            rw [Slice.len_val] at hW; omega
          | tail_lt_fits _ hAdd hFits =>
            have hEnd := usize_add_ok_val_push hAdd
            have hLt : _ < m.offset.val := hFits
            rw [hEnd, Slice.len_val] at hLt
            omega

end Push

section Ahead

variable {UM U P Rows Addr : Type}
private abbrev uRowsAh (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- `t` is the same native entry before and after, with its octets, at the same
index. Its row kept its lookup and every older entry, and may hold more behind. -/
def ColdWildcardTracked.KeptAhead (mem : memory.Memory UM U P Rows Addr) (before after : Rows)
    (t : ColdWildcardTracked) : Prop :=
  ∃ old new es more met met' m check, ∃ pay pay' : Slice U8,
    (uRowsAh mem).row before t.occ.slot = ok (some old) ∧ (uRowsAh mem).row after t.occ.slot = ok (some new) ∧
    new.wait_v6 = old.wait_v6 ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      old.tx es met pay ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      new.tx (es ++ more) met' pay' ∧
    es[t.pos]? = some m ∧ t.phase.queuedCheck = some check ∧
    ColdWildcardEntryMatch t.occ check pay.val m ∧ ColdWildcardEntryMatch t.occ check pay'.val m

/-- Every wildcard tracked before the push. -/
theorem ColdWildcardManyResolvingBody.kept_ahead {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {s s' : Udp UM U P Rows Addr} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {lookups : ColdWildcardLookups}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {slot : Usize} {row : Socket U P} {tx' : Queue U P} {es more : List Meta} {met met' : Slice Meta}
    {pay pay' : Slice U8}
    (b : ColdWildcardManyResolvingBody mem c s q ups n tagged tracked lookups refusal)
    (w : UdpRowWritten mem s s' slot row { row with tx := tx' })
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      row.tx es met pay)
    (view' : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      tx' (es ++ more) met' pay')
    (keeps : ∀ e ∈ es, octetsOf pay'.val e = octetsOf pay.val e) :
    ∀ t ∈ tracked, t.KeptAhead mem s.rows s'.rows := by
  intro t ht
  obtain ⟨inside, old, read⟩ := b.present t ht
  obtain ⟨es₀, met₀, pay₀, tx⟩ := (b.fifo _ old inside read).tx
  obtain ⟨m, check, at_, checked, entry⟩ := tx.wildcards t ht rfl
  by_cases here : t.occ.slot = slot
  · obtain rfl := Option.some.inj (Library.ok_inj (w.read.symm.trans (here ▸ read)))
    obtain ⟨rfl, rfl, rfl⟩ := view_det view tx.view
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp at_
    exact ⟨row, { row with tx := tx' }, es, more, met, met', m, check, pay, pay', read,
      by rw [here]; exact w.written, rfl, view, view',
      at_, checked, entry, { entry with octetsEq := (keeps m (eq ▸ List.getElem_mem lt)).trans entry.octetsEq }⟩
  · exact ⟨old, old, es₀, [], met₀, met₀, m, check, pay₀, pay₀, read, (w.other _ here).trans read, rfl, tx.view,
      by rw [List.append_nil]; exact tx.view, at_, checked, entry, entry⟩

/-- The table after a wildcard `t` was pushed last on its row. -/
theorem ColdWildcardManyBody.append_checked {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {s s' : Udp UM U P Rows Addr} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {t : ColdWildcardTracked} {check : SourceCheck} {row : Socket U P} {tx' : Queue U P} {es : List Meta}
    {m : Meta} {met met' : Slice Meta} {pay pay' : Slice U8}
    (b : ColdWildcardManyBody mem c s q ups n tagged tracked refusal) (slotLt : t.occ.slot.val < n.val)
    (w : UdpRowWritten mem s s' t.occ.slot row { row with tx := tx' })
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      row.tx es met pay)
    (view' : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      tx' (es ++ [m]) met' pay')
    (length : pay'.length = pay.length) (keeps : ∀ e ∈ es, octetsOf pay'.val e = octetsOf pay.val e)
    (last : t.pos = es.length) (phase : t.QueuedPhase c s.chosen s.send_error)
    (checked : t.phase.queuedCheck = some check) (entry : ColdWildcardEntryMatch t.occ check pay'.val m) :
    ColdWildcardManyBody mem c s' q ups n tagged (tracked ++ [t]) refusal := by
  obtain ⟨es₀, met₀, pay₀, queue⟩ := (b.fifo _ row slotLt w.read).tx
  obtain ⟨rfl, rfl, rfl⟩ := view_det view queue.view
  have before : ∀ o ∈ tracked, o.occ.slot = t.occ.slot → o.pos < es.length := fun o ho hSlot =>
    let ⟨_, _, hGet, _⟩ := queue.wildcards o ho hSlot
    (List.getElem?_eq_some_iff.mp hGet).1
  have top : coldWildcardAt (tracked ++ [t]) t.occ.slot 0 =
      (coldWildcardAt tracked t.occ.slot 0 || decide (es.length = 0)) := by
    simp [coldWildcardAt, last]
  -- An empty queue holds no ordinary packet and has no waiter.
  have empty : es.length = 0 → row.wait_v6 = .None ∧ pendingAtRow t.occ.slot tagged = [] := by
    intro h0
    obtain rfl := List.eq_nil_of_length_eq_zero h0
    exact ⟨b.emptyReady _ row slotLt w.read (UScalar.eq_of_val_eq queue.view.len),
      List.forall₂_nil_left_iff.mp queue.ordinary⟩
  have oldHead : es.length ≠ 0 → _ := fun h0 => b.heads _ row slotLt w.read fun hz =>
    h0 (by have := queue.view.len; rw [hz] at this; exact this.symm)
  rw [w.fields]
  refine b.write_tx slotLt w.read w.count w.written w.other (fun o ho => ?_) ?_ (fun o ho _ => ?_)
    ⟨es ++ [m], met', pay', view', length ▸ queue.cap, fun o ho hSlot => ?_, ?_⟩ ?_ (fun h0 => ?_)
    fun packet hp => ?_
  · simp only [List.mem_append, List.mem_singleton, or_iff_left_iff_imp]
    rintro rfl; exact (ho rfl).elim
  · refine List.pairwise_append.mpr ⟨b.ordered, List.pairwise_singleton _ _, fun o ho o' ho' hSlot => ?_⟩
    obtain rfl := List.mem_singleton.mp ho'
    rw [last]; exact before o ho hSlot
  · rcases List.mem_append.mp ho with old | new
    · exact b.queuedPhase o old
    · obtain rfl := List.mem_singleton.mp new; exact phase
  · rcases List.mem_append.mp ho with old | new
    · obtain ⟨x, sc, hGet, hCheck, hEntry⟩ := queue.wildcards o old hSlot
      obtain ⟨hLt, hEq⟩ := List.getElem?_eq_some_iff.mp hGet
      exact ⟨x, sc, by rw [List.getElem?_append_left hLt]; exact hGet, hCheck,
        { hEntry with octetsEq := (keeps x (hEq ▸ List.getElem_mem hLt)).trans hEntry.octetsEq }⟩
    · obtain rfl := List.mem_singleton.mp new
      exact ⟨m, check, by rw [last]; simp, checked, entry⟩
  · rw [coldWildcardOrdinaryFrom_append, coldWildcardOrdinaryFrom_tracked _ (by simp [coldWildcardAt, last]),
      List.append_nil, coldWildcardOrdinaryFrom_congr (tracked := tracked)]
    · obtain ⟨hLen, hGet⟩ := List.forall₂_iff_get.mp queue.ordinary
      refine List.forall₂_iff_get.mpr ⟨hLen, fun k h₁ h₂ => ?_⟩
      have sent := hGet k h₁ h₂
      have octets := keeps _ (mem_of_coldWildcardOrdinaryFrom (List.get_mem _ ⟨k, h₁⟩))
      exact { sent with data := by rw [octets]; exact sent.data }
    · intro j _ hi
      have : es.length ≠ j := by omega
      simp [coldWildcardAt, last, this]
  · rw [top]
    by_cases h0 : es.length = 0
    · simpa [h0] using (empty h0).1
    · have old := oldHead h0
      split at old
      · rename_i hTracked; simpa [hTracked] using old
      · rename_i hTracked; simpa [hTracked, h0] using fun _ => old
  · have := view'.len
    rw [h0] at this
    simp at this
  · rw [top] at hp
    by_cases h0 : es.length = 0
    · rw [(empty h0).2] at hp; simp at hp
    · exact b.tailsReady _ packet (by simpa [h0] using hp)

end Ahead

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- The send queues of the sockets a history describes read back. -/
theorem ColdWildcardResolvingHistory.At.send_reads {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : ColdWildcardResolvingHistory} {set : Sockets} {slot : Usize} {row : Socket U P}
    (initial : history.At udp c₀ facts₀ n set)
    (read : (udpRowsOf udp).row set.udp.udp.rows slot = ok (some row)) :
    ∃ es met, ∃ pay : Slice U8, View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx es met pay := by
  obtain ⟨_, _, _, _, st⟩ := initial
  have inside : slot.val < n.val := by
    by_contra past
    cases Library.ok_inj (read.symm.trans (storage.rows.2.2.1 _ _ slot st.body.count (Nat.le_of_not_lt past)))
  obtain ⟨es, met, pay, tx⟩ := (st.body.fifo slot row inside read).tx
  exact ⟨es, met, pay, tx.view⟩

/-- A wildcard `t` was pushed last on its row of the actual sockets. The events
its owner records do not touch the table. -/
theorem ColdWildcardResolvingHistory.At.wildcard_appended {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : ColdWildcardResolvingHistory} {set : Sockets} {us' : UdpSocks} {t : ColdWildcardTracked}
    {check : SourceCheck} {row : Socket U P} {tx' : Queue U P} {es : List Meta} {m : Meta}
    {met met' : Slice Meta} {pay pay' : Slice U8}
    (initial : history.At udp c₀ facts₀ n set) (count : us'.count = set.udp.count)
    (w : UdpRowWritten (udpMemOf udp) set.udp.udp us'.udp t.occ.slot row { row with tx := tx' })
    (view : View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx es met pay)
    (view' : View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst tx' (es ++ [m]) met' pay')
    (length : pay'.length = pay.length) (keeps : ∀ e ∈ es, octetsOf pay'.val e = octetsOf pay.val e)
    (last : t.pos = es.length)
    (phase : t.phase = .unchecked ∨ t.phase = .syncedHeld ∧
      coldWildcardFallbackOk t.occ.family set.udp.udp.source4 set.udp.udp.source6 = true)
    (checked : t.phase.queuedCheck = some check) (entry : ColdWildcardEntryMatch t.occ check pay'.val m)
    (noted : List ColdWildcardEvent) :
    (∀ o ∈ history.base.tracked, o.KeptAhead (udpMemOf udp) set.udp.udp.rows us'.udp.rows) ∧
    (∀ o ∈ history.base.tracked, o.occ.slot = t.occ.slot → o.pos < es.length) ∧
    (history.next ⟨[], [], noted⟩ (history.base.tracked ++ [t]) history.base.refusal history.lookups []).At
      udp c₀ facts₀ n { set with udp := us' } := by
  have rows := udpRowsOkOfLawful storage.rows
  obtain ⟨named, logged, q, tagged, st⟩ := initial
  have inside : t.occ.slot.val < n.val := by
    by_contra past
    cases Library.ok_inj (w.read.symm.trans (rows.past _ _ _ st.body.count (Nat.le_of_not_lt past)))
  have ahead := st.body.kept_ahead w view view' keeps
  obtain ⟨es₀, met₀, pay₀, queue⟩ := (st.body.fifo _ row inside w.read).tx
  obtain ⟨rfl, rfl, rfl⟩ := view_det view queue.view
  refine ⟨ahead, fun o ho hSlot => ?_, count.trans named, ?_, q, tagged, ?_⟩
  · obtain ⟨_, _, hGet, _⟩ := queue.wildcards o ho hSlot
    exact (List.getElem?_eq_some_iff.mp hGet).1
  · intro i hop some_
    obtain ⟨o, ho, at_, pos, source, log⟩ := logged i hop some_
    exact ⟨o, List.mem_append_left _ ho, at_, pos, source, List.mem_append_left _ log⟩
  obtain ⟨p, cleared, stP⟩ := st.ready rows
  obtain ⟨p', cleared', write⟩ := cleared.row_written rows w rfl
  have write : UdpRowWritten (udpMemOf udp) p p' t.occ.slot ((history.lookups t.occ.slot).clear row)
      { (history.lookups t.occ.slot).clear row with tx := tx' } := by
    cases l : history.lookups t.occ.slot <;> (rw [l] at write; exact write)
  have viewP : View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst ((history.lookups t.occ.slot).clear row).tx es met
      pay := by
    rw [ColdWildcardLookup.clear_tx]; exact view
  have phaseP : t.QueuedPhase (cfgWithLive c₀ q.live) p.chosen p.send_error := by
    unfold ColdWildcardTracked.QueuedPhase
    rcases phase with new | ⟨held, fallback⟩
    · rw [new]; trivial
    · rw [held]
      rw [st.body.config.source4, st.body.config.source6] at fallback
      exact fallback
  have body := stP.body.append_checked inside write viewP view' length keeps last phaseP checked entry
  have errorP : p'.send_error = p.send_error := by rw [write.fields]
  have error : us'.udp.send_error = set.udp.udp.send_error := by rw [w.fields]
  change ColdWildcardManyResolvingState _ c₀ facts₀ n us'.udp (history.base.events.ordinary ++ [])
    (history.base.events.pulls ++ []) q tagged _ history.lookups history.base.refusal
  rw [List.append_nil, List.append_nil]
  exact ColdWildcardManyOwingState.of_ready rows
    ⟨stP.run, stP.kept, body.config.send_error, body, fun free => stP.slotSound (errorP.symm.trans free)⟩ cleared'
    (fun i some_ => let ⟨o, ho, rest⟩ := st.body.lookupHead i some_; ⟨o, List.mem_append_left _ ho, rest⟩)
    fun free => st.lookupSound (error.symm.trans free)

#print axioms queue_push_room
#print axioms ColdWildcardManyBody.append_checked
#print axioms ColdWildcardResolvingHistory.At.wildcard_appended

end StackGlue.Poll
