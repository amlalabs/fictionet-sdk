import StackProofs.Top.Glue.PollUdpPublicResolvingSourceIngressState
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceIngressReadNative

/-! # The oldest datagram of a row across an ingress

Arrivals only add at the end of a receive queue. So a datagram a handle could read
before them is still the one it reads after them, and the first one queued on an
empty row is what its handle reads next. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {history : PublicSourceHistory}
variable {events : List RetainedUdpEvent} {pulls : List UdpPullHistoryItem} {gained : List UdpRxGain}

private theorem entries_after_tag (notes : List UdpNote) (l : List sockets.UdpEntry) (i : Nat) :
    (udpEntriesAfter notes l)[i]?.map (·.tag) = l[i]?.map (·.tag) := by
  induction notes generalizing l with
  | nil => rfl
  | cons note rest next =>
    refine (next (l.modify note.1.val (udpEntryNoted note.2))).trans ?_
    rw [List.getElem?_modify]
    cases l[i]? with
    | none => rfl
    | some entry =>
      by_cases here : note.1.val = i
      · simp only [here, ↓reduceIte, Option.map_some]
        obtain ⟨_, _, state, _, _, _, _⟩ := entry
        cases state <;> rfl
      · simp [here]

/-- The notes change no name, so every handle finds the row it found. -/
theorem UdpEntriesNoted.row_of {before after : sockets.udp.UdpSockets UM UE U P Rows Addr} {notes : List UdpNote}
    (noted : UdpEntriesNoted udp before after notes) (handle : sockets.UdpHandle) :
    sockets.udp.UdpSockets.row_of udp after handle = sockets.udp.UdpSockets.row_of udp before handle := by
  obtain ⟨old, new, readOld, readNew, value⟩ := noted.entries
  have tags := entries_after_tag notes old.val (UScalar.cast UScalarTy.Usize handle.row).val
  rw [← value, ← slice_getElem?_eq_val, ← slice_getElem?_eq_val] at tags
  unfold sockets.udp.UdpSockets.row_of
  simp only [lift, readOld, readNew, Std.bind_ok, core.slice.Slice.get]
  generalize new[UScalar.cast UScalarTy.Usize handle.row]? = x at tags ⊢
  generalize old[UScalar.cast UScalarTy.Usize handle.row]? = y at tags ⊢
  cases x <;> cases y <;> simp_all

/-- The receive queues of the sockets a history describes read back. -/
theorem PublicSourceHistory.OnRows.readable (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    {set : Socks} (at_ : history.OnRows udp c₀ facts₀ n set) : UdpRxReadable udp set.udp := by
  obtain ⟨_, _, _, st⟩ := at_
  intro slot row read
  have inside : slot.val < n.val := by
    by_contra past
    cases Library.ok_inj (read.symm.trans (storage.rows.2.2.1 _ _ slot st.body.count (Nat.le_of_not_lt past)))
  obtain ⟨es, met, pay, rx⟩ := (st.body.fifo slot row inside read).rx
  exact ⟨es, met, pay, rx.view, rx.datagrams⟩

/-- The row a handle reads after the ingress, with what its queue holds. -/
private theorem PublicSourceIngress.found (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    {before after : Socks} (done : PublicSourceIngress udp c₀ facts₀ n history before after events pulls gained)
    {handle : sockets.UdpHandle} {slot : Usize} {row : Socket U P} {m : Meta} {rest : List Meta} {met : Slice Meta}
    {pay : Slice U8} (rowOf : sockets.udp.UdpSockets.row_of udp before.udp handle = ok (.Ok slot))
    (read : udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
      after.udp.udp.rows slot = ok (some row))
    (view : View udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_PayloadSliceU8Inst row.rx (m :: rest) met pay) :
    ∃ back, UdpHeadFound udp after.udp handle slot row back m rest met pay := by
  obtain ⟨es, _, _, view', datagrams⟩ := done.at_.readable storage slot row read
  obtain ⟨rfl, _, _⟩ := view_det view' view
  obtain ⟨place, back, read', access⟩ := storage.rows.1 after.udp.udp.rows slot
  obtain rfl := Library.ok_inj (read'.symm.trans read)
  exact ⟨back, by rw [done.entries.row_of]; exact rowOf, read, access, view, datagrams m List.mem_cons_self⟩

theorem PublicSourceIngress.head_kept (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    {before after : Socks} (done : PublicSourceIngress udp c₀ facts₀ n history before after events pulls gained)
    {handle : sockets.UdpHandle} {slot : Usize} {row : Socket U P} {back : Option (Socket U P) → Rows}
    {m : Meta} {rest : List Meta} {met : Slice Meta} {pay : Slice U8}
    (head : UdpHeadFound udp before.udp handle slot row back m rest met pay) :
    ∃ row' back' m' rest' ms met' pay',
      UdpHeadFound udp after.udp handle slot row' back' m' (rest' ++ ms) met' pay' ∧
      udpReadOctets pay'.val m' = udpReadOctets pay.val m ∧ udpReadPeer m' = udpReadPeer m ∧
      rest'.map (waitingOf pay'.val) = rest.map (waitingOf pay.val) ∧
      ms.map (.of slot pay'.val) = udpGainedOn gained slot := by
  cases done.rows.row slot with
  | none old => cases Library.ok_inj (old.symm.trans head.read)
  | @some old new old_ read' _ _ grew =>
    obtain rfl := Option.some.inj (Library.ok_inj (old_.symm.trans head.read))
    obtain ⟨kept, ms, met', pay', view, older, gains⟩ := grew _ _ _ head.view
    obtain ⟨m', rest', rfl, sameHead, restKept⟩ := List.map_eq_cons_iff.mp older
    obtain ⟨hLocal, hRemote, hPort, _, hEntry, hData⟩ := Waiting.mk.inj sameHead
    obtain ⟨back', found⟩ := done.found storage head.rowOf read' view
    exact ⟨new, back', m', rest', ms, met', pay', found,
      by simp only [udpReadOctets, optLen, hData, hEntry],
      by simp only [udpReadPeer, hRemote, hPort, hLocal], restKept, gains⟩

theorem PublicSourceIngress.first_read (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    {before after : Socks} (done : PublicSourceIngress udp c₀ facts₀ n history before after events pulls gained)
    {handle : sockets.UdpHandle} {slot : Usize} {row : Socket U P}
    (rowOf : sockets.udp.UdpSockets.row_of udp before.udp handle = ok (.Ok slot))
    (read : udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
      before.udp.udp.rows slot = ok (some row)) (empty : row.rx.len = 0#usize)
    {first : UdpRxGain} {later : List UdpRxGain} (gain : udpGainedOn gained slot = first :: later) :
    ∃ row' back' m rest met' pay', UdpHeadFound udp after.udp handle slot row' back' m rest met' pay' ∧
      UdpRxGain.of slot pay'.val m = first ∧ rest.map (.of slot pay'.val) = later := by
  obtain ⟨es, met, pay, view, _⟩ := done.start.readable storage slot row read
  obtain rfl : es = [] := List.length_eq_zero_iff.mp (by rw [← view.len, empty]; rfl)
  cases done.rows.row slot with
  | none old => cases Library.ok_inj (old.symm.trans read)
  | @some old new old_ read' _ _ grew =>
    obtain rfl := Option.some.inj (Library.ok_inj (old_.symm.trans read))
    obtain ⟨kept, ms, met', pay', view', older, gains⟩ := grew _ _ _ view
    obtain rfl : kept = [] := List.map_eq_nil_iff.mp older
    rw [gain] at gains
    cases ms with
    | nil => cases gains
    | cons m rest =>
      obtain ⟨one, others⟩ := List.cons.inj gains
      obtain ⟨back', found⟩ := done.found storage rowOf read' view'
      exact ⟨new, back', m, rest, met', pay', found, one, others⟩

#print axioms PublicSourceIngress.head_kept
#print axioms PublicSourceIngress.first_read

end StackGlue.Poll
