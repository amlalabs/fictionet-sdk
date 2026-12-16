import StackProofs.Top.Glue.PollNetTraceUdpSendAccept
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeTable

/-! # `send_slice` on a reached state

The table may have rows still leaving. The call is the step of the model, or it queued a
datagram from 0.0.0.0 under the address acquisition permission, which the source history
has no place for yet. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- The entries still stand for the rows after `send_slice`, whatever it answers. -/
theorem udpSockets_send_slice_occupied {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : UdpSocks} {handle : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {answer : core.result.Result Unit sockets.udp.UdpSendError} {capacity : Usize}
    (table : UdpSocketOccupiedTable udp before capacity) (minted : handle.tag ≠ 0#u64)
    (ran : sockets.udp_calls.UdpSockets.send_slice udp before handle data to_ = ok (answer, after)) :
    UdpSocketOccupiedTable udp after capacity := by
  obtain ⟨set, count, rowCount⟩ := udpSockets_send_slice_fields storage entriesLaw ran
  cases udpSockets_send_slice_gives_up storage entriesLaw ran with
  | invalidHandle _ same_ => rw [same_]; exact table
  | named selected entries rows =>
    exact UdpSlotWritten.occupied ⟨entries, rows⟩ table set count rowCount (selected.named table minted) rfl rfl rfl

/-- It gives up the reservation of its own entry, and the others stay. -/
theorem udpSockets_send_slice_rooms {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : UdpSocks} {handle : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {answer : core.result.Result Unit sockets.udp.UdpSendError} (rooms : UdpRoomsMade udp before)
    (ran : sockets.udp_calls.UdpSockets.send_slice udp before handle data to_ = ok (answer, after)) :
    UdpRoomsMade udp after := by
  cases udpSockets_send_slice_gives_up storage entriesLaw ran with
  | invalidHandle _ same_ => rw [same_]; exact rooms
  | named _ entries rows => exact rooms.slot ⟨entries, rows⟩ fun stands => absurd rfl stands

/-- A taken `send_slice`: what it read, its push, and the one row it wrote. -/
theorem udpSockets_send_slice_pushed {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : UdpSocks} {handle : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    (ran : sockets.udp_calls.UdpSockets.send_slice udp before handle data to_ = ok (.Ok (), after)) :
    ∃ slot row entry loc sc tx', UdpReadySendInput udp before handle data to_ slot row entry loc sc ∧
      Queue.push (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
        (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst row.tx loc to_.remote.address to_.remote.port
        (.Outbound row.port sc 0#u8 entry.hop_limit entry.df_mode) data = ok (true, tx') ∧
      UdpSendRowWritten (udpMemOf udp) before.udp after.udp slot row { row with tx := tx' } := by
  obtain ⟨slot, row, entry, loc, sc, input⟩ := udpReadySendInput_of_send_slice storage entriesLaw ran
  obtain ⟨_, _, rowCount⟩ := udpSockets_send_slice_fields storage entriesLaw ran
  have others : ∀ j, j ≠ slot → (udpRowsOf udp).row after.udp.rows j = (udpRowsOf udp).row before.udp.rows j := by
    cases udpSockets_send_slice_gives_up storage entriesLaw ran with
    | invalidHandle _ same_ => rw [same_]; exact fun _ _ => rfl
    | named selected _ rows =>
      obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (selected.selected.symm.trans input.rowOf))
      exact rows
  obtain ⟨entries, readEntries, entryAt⟩ := input.entryAt
  unfold sockets.udp_calls.UdpSockets.send_slice at ran
  rw [input.rowOf, Std.bind_ok] at ran
  dsimp only at ran
  obtain ⟨es, eBack, hRef, hMut, _⟩ := entriesLaw before.entries
  obtain rfl := Library.ok_inj (readEntries.symm.trans hRef)
  rw [hMut, Std.bind_ok] at ran
  simp only [core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair, entryAt] at ran
  obtain ⟨oRow, rowBack, hRead, hRowMut⟩ := storage.rows.1 before.udp.rows slot
  obtain rfl := Library.ok_inj (input.rowAt.symm.trans hRead)
  simp only [hRowMut, Std.bind_ok, uncurry_apply_pair] at ran
  rw [input.source, Std.bind_ok] at ran
  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
  obtain ⟨⟨b, tx'⟩, push, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ran
    cases (Prod.mk.inj (Library.ok_inj ran)).1
  | true =>
    simp only [↓reduceIte] at ran
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
    exact ⟨slot, row, entry, loc, sc, tx', input, push, rfl, rowCount, input.rowAt,
      by simpa using (storage.rows.2.1 before.udp.rows slot row rowBack hRowMut { row with tx := tx' }).2 slot,
      others, rfl, rfl, rfl, rfl, rfl⟩

/-- The push on a queue that is read: one datagram more, last, with the caller's octets. -/
theorem udpQueue_push_pushed {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem) {q q' : Queue U P}
    {es : List Meta} {met : Slice Meta} {pay data : Slice U8} {loc rem : addresses.Address} {port : U16} {entry : Entry}
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst q es met pay)
    (push : Queue.push mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst q loc rem port entry data =
        ok (true, q')) :
    ∃ at' met' pay', UdpSendPushed mem q q' es met met' pay pay'
        (UdpBuild.queueMeta loc rem port at' (Slice.len data) entry) ∧
      octetsOf pay'.val (UdpBuild.queueMeta loc rem port at' (Slice.len data) entry) = data.val := by
  have room : pay.length + data.length ≤ Usize.max := by
    have := queue_push_room view push
    have := view.fitsP
    omega
  obtain ⟨taken, tx₁, out⟩ := push_tx_view _ _ _ _ (Lawful.of_chain storage.metas) (Lawful.of_chain storage.payload)
    view loc rem port entry data room
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (out.call.symm.trans push))
  obtain ⟨at', met', pay', queued⟩ := out.queued rfl
  exact ⟨at', met', pay', ⟨view, queued.view, queued.pay_len, queued.keeps⟩, queued.reads⟩

/-- The call is a send from 0.0.0.0 on a socket with the permission. -/
def UdpSliceWaits (udp : sockets.UdpMemory UM UE U P Rows Addr) (before : UdpSocks) (handle : sockets.UdpHandle)
    (to_ : sockets.udp.UdpTo) : Prop :=
  ∃ slot row, sockets.udp.UdpSockets.row_of udp before handle = ok (.Ok slot) ∧
    (udpRowsOf udp).row before.udp.rows slot = ok (some row) ∧ row.bootstrap = .Acquiring ∧
    to_.local = some (coldWildcardZeroAddr .v4)

/-- `udpSendSlice` moves a reached state to a reached state, or waits. -/
theorem PublicCall.udpSendSlice_steps_or_waits {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {answer : core.result.Result Unit sockets.udp.UdpSendError} {next : p.UdpTable}
      (ran : sockets.udp_calls.UdpSockets.send_slice p.udp before.sockets.udp handle data to_ = ok
      (answer, next)) :
    (PublicCall.udpSendSlice (p := p) (before := before) handle minted data to_ answer next ran : PublicCall p
      before (before.withUdp next)).Steps model ∨
      answer = .Ok () ∧ UdpSliceWaits p.udp before.sockets.udp handle to_ := by
  have storage := p.storage.udpLayer
  have laws := udpRowsOkOfLawful storage.rows
  have table := udpSockets_send_slice_occupied storage p.storage.udpEntries reached.udp.carrier.table minted ran
  have rooms := udpSockets_send_slice_rooms storage p.storage.udpEntries reached.udp.rooms ran
  cases answer with
  | Err why =>
    obtain ⟨_, same_, _⟩ := udp_send_slice_refused_of_run storage p.storage.udpEntries ran
    exact .inl (.udpRan (run := []) (items := []) rfl reached (fun _ here => nomatch here) table rooms
      (by rw [same_.sameFields]; exact ⟨rfl, rfl⟩) fun q tagged st =>
      ⟨q, by simpa using (st.framed laws (same_.sourceFrame _)).2 (by rw [same_.sameFields])⟩)
  | Ok _ =>
    obtain ⟨slot, row, entry, loc, sc, tx', input, push, wrote⟩ :=
      udpSockets_send_slice_pushed storage p.storage.udpEntries ran
    have inside : slot.val < model.base.udpRows.val := by
      by_contra past
      cases Library.ok_inj (input.rowAt.symm.trans
        (laws.past _ _ _ reached.udp.carrier.table.rowCount (Nat.le_of_not_lt past)))
    obtain ⟨_, q₀, tagged₀, st₀⟩ := reached.udp.carrier.rows
    obtain ⟨es, met, pay, queue⟩ := (st₀.body.fifo slot row inside input.rowAt).tx
    obtain ⟨at', met', pay', pushed, reads⟩ := udpQueue_push_pushed storage queue.view push
    rcases (udpSendEnds_of_run (st₀.checks slot row input.rowAt) input.source).check with
      ⟨rfl, permitted, asked, zero⟩ | current₀
    · exact .inr ⟨rfl, slot, row, input.rowOf, input.rowAt, permitted, by rw [asked, zero]⟩
    let s := publicUdpSendOf slot row entry to_ data loc sc
    refine .inl (.udpAccepted rfl reached table rooms (by rw [wrote.fields]; exact ⟨rfl, rfl⟩) s es.length fun q tagged st => ?_)
    have ends := udpSendEnds_of_run (st.checks slot row input.rowAt) input.source
    refine st.pushed (s := s) model.base.udpLayer.send_facts inside wrote pushed
      ⟨rfl, rfl, rfl, rfl, reads, by simp [s, publicUdpSendOf]⟩
      ⟨ends.srcPort, ends.dstPort, ends.family, ends.nonzero⟩ ?_
    rcases ends.check with ⟨boot, _⟩ | current
    · rw [boot] at current₀; rcases current₀ with no | ⟨no, _⟩ <;> cases no
    · exact current

#print axioms PublicCall.udpSendSlice_steps_or_waits
#print axioms udpSockets_send_slice_occupied
#print axioms udpSockets_send_slice_pushed
#print axioms udpQueue_push_pushed

end StackGlue.Poll
