import StackProofs.Top.Accept.UdpWaiting
import StackProofs.Top.Glue.PollPublicClockContextObservationsWake
import UdpLayer.Top.PutOffOnly
import UdpLayer.Top.Wake

/-! # The datagram that waits longest is the first of its row

While no report is owed, the oldest datagram that waits in a slot stands first in the send queue of the row
(`waiting_first`). So where UDP asks for no poll now, the layers below put that one off (`waiting_put_off`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerRfc UdpLayerSim UdpLayerTop UdpQueue

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- The entry `head` of a send queue goes where the accepted datagram `sent` asked. -/
structure GoesAs (head : Meta) (sent : PublicUdpSend) : Prop where
  source : head.local = sent.source
  remote : head.remote = sent.to_.remote.address
  tos : tosOf head = 0#u8

private theorem goes_as_source {e : PublicSourceEntry} {check : SourceCheck} {pay : List U8} {head : Meta}
    {sent : PublicUdpSend} (match_ : e.Match pay head) (wire : PublicSourceWire e check pay head)
    (sends : e.occ.Sends sent) : GoesAs head sent := by
  refine ⟨?_, wire.remoteEq.trans sends.remote, by rw [tosOf, wire.entryEq]⟩
  cases e with
  | wildcard t =>
    have is_ : ColdWildcardEntryMatch t.occ t.check pay head := match_.entry
    have goes : t.occ.Sends sent := sends
    exact is_.localEq.trans goes.source
  | named t =>
    have is_ : ExplicitUdpEntry t.occ t.check pay head := match_.entry
    have goes : t.occ.Sends sent := sends
    exact is_.localEq.trans goes.source
  | bootstrap t =>
    have is_ : BootstrapUdpEntry t.occ t.check pay head := match_.entry
    have goes : t.occ.Sends sent := sends
    exact is_.localEq.trans goes.source

private theorem goes_as_ordinary {c : Cfg} {ports boots : List Udp.Host.ReceivePort} {pay : List U8} {head : Meta}
    {packet : Udp.Host.PendingSend} {sent : PublicUdpSend} (is_ : RetainedSendOf c ports boots pay head packet)
    (request : packet.request = sent.request) (source : packet.reportedSource = some (toAddress sent.source)) :
    GoesAs head sent := by
  obtain ⟨_, entry, -, tos, -⟩ := is_.outbound
  refine ⟨toAddress_inj (Option.some.inj (is_.reported.symm.trans source)),
    toAddress_inj (is_.destination.trans (congrArg _ request)), ?_⟩
  rw [tosOf, entry]
  rw [request] at tos
  exact UScalar.eq_of_val_eq tos

variable {p : PublicProfile} {before : p.State} {n : Nat} {r : Records} {m : PublicModel p} {slot : Usize}

local notation "rows" => p.udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst

/-- A slot where a datagram waits has a row. -/
private theorem waiting_row (reached : PublicUdpReached p before.sockets m) (records : RecordsOf n m r)
    (unowed : before.sockets.udp.udp.send_error = none) (some_ : waiting r slot ≠ []) :
    ∃ row, (rows).row before.sockets.udp.udp.rows slot = ok (some row) := by
  obtain ⟨_, _, state, aligned⟩ := reached.aligned
  obtain ⟨_, ledger, _⟩ := reached.ledger
  have queued := waiting_queued reached records unowed slot
  obtain ⟨x, there⟩ := List.exists_mem_of_ne_nil _ (some_ ∘ List.map_eq_nil_iff.mp)
  obtain ⟨entry, picked, -⟩ := List.mem_map.mp (queued ▸ there)
  obtain ⟨here, is_⟩ := List.mem_filter.mp picked
  obtain ⟨rfl, waits⟩ := of_decide_eq_true is_
  obtain ⟨place, at_⟩ := Option.isSome_iff_exists.mp waits
  have holds := ledger.holds entry here place at_
  cases place with
  | source e =>
    rw [← PublicSourceOccurrence.Sends.slot holds]
    exact (state.body.present e (aligned.sources ▸ List.mem_filterMap.mpr
      ⟨entry, here, by rw [PublicUdpOrdinalEntry.sourceEntry, at_]; rfl⟩)).2
  | ordinary i _ packet =>
    rw [← holds.1]
    exact (state.body.tagPresent (i, packet) (aligned.ordinary ▸ List.mem_filterMap.mpr
      ⟨entry, here, by rw [PublicUdpOrdinalEntry.ordinaryEntry, at_]; rfl⟩)).2

/-- The first entry of a row is an accepted datagram at place 0. -/
private theorem first_accepted (reached : PublicUdpReached p before.sockets m) {row : Socket p.U p.P} {head : Meta}
    {later : List Meta} {metas : Slice Meta} {octets : Slice U8}
    (at_ : (rows).row before.sockets.udp.udp.rows slot = ok (some row))
    (tx : View p.udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      p.udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_PayloadSliceU8Inst row.tx (head :: later) metas octets) :
    ∃ (id : Nat) (entry : PublicUdpOrdinalEntry), m.accepted[id]? = some entry ∧ entry.place slot = some 0 ∧
      GoesAs head entry.accepted := by
  obtain ⟨_, _, state, aligned⟩ := reached.aligned
  obtain ⟨_, ledger, _⟩ := reached.ledger
  have holds {id : Nat} {entry : PublicUdpOrdinalEntry} (read : m.accepted[id]? = some entry) :=
    ledger.holds entry (List.mem_of_getElem? read)
  have queued : UdpQueuedAt p.udp.fictionet_layer_udpmemoryMemoryInst before.sockets.udp.udp slot 0 row (head :: later)
    metas octets head := ⟨at_, tx, rfl⟩
  cases front : publicSourceAt m.udp.entries slot 0 with
  | true =>
    obtain ⟨e, inside, rfl, zero⟩ := publicSourceAt_iff.mp front
    obtain ⟨id, entry, read, is_, -⟩ := aligned.queued_source_id state.body.ordered inside
    obtain ⟨match_, _, wire⟩ := state.body.front inside (zero ▸ queued)
    exact ⟨id, entry, read, zero ▸ PublicUdpOrdinalEntry.place_source is_,
      goes_as_source match_ wire (holds read _ (PublicUdpOrdinalEntry.queued_source is_))⟩
  | false =>
    obtain ⟨_, packet, _, split, count, is_, -⟩ := state.body.ordinary_front
      (udp_row_inside p.storage.udpLayer.rows state.body.count at_) queued front
    obtain ⟨a, entry, b, parts, rfl, pick, -⟩ := publicUdpOrdinaryLedger_split (aligned.ordinary.trans split)
    have picked : entry.ordinaryAt slot = some packet := by simp [PublicUdpOrdinalEntry.ordinaryAt, pick]
    have read : m.accepted[a.length]? = some entry := by rw [parts]; simp
    obtain ⟨_, waits⟩ := PublicUdpOrdinalEntry.queued_packet picked
    obtain ⟨-, request, source, -⟩ := holds read _ waits
    exact ⟨a.length, entry, read, reached.order.ordinary_place aligned parts picked front count,
      goes_as_ordinary is_ request source⟩

/-- **The oldest datagram that waits is the first of its row.** -/
theorem waiting_first (reached : PublicReached p before m) (records : RecordsOf n m r)
    (unowed : before.sockets.udp.udp.send_error = none) {x : Nat × Datagram} {others : List (Nat × Datagram)}
    (waits : waiting r slot = x :: others) :
    ∃ row head later metas octets sent, (rows).row before.sockets.udp.udp.rows slot = ok (some row) ∧
      View p.udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
        p.udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_PayloadSliceU8Inst row.tx (head :: later) metas octets ∧
      x.2 = datagramOf sent ∧ GoesAs head sent := by
  obtain ⟨row, at_⟩ := waiting_row reached.udp records unowed (waits ▸ List.cons_ne_nil _ _)
  obtain ⟨_, _, state, _⟩ := reached.udp.aligned
  obtain ⟨es, metas, octets, tx⟩ :=
    (state.body.fifo slot row (udp_row_inside p.storage.udpLayer.rows state.body.count at_) at_).tx
  have long := tx.view.len.symm.trans (waiting_length reached records unowed at_ tx.view)
  rw [waits] at long
  cases es with
  | nil => cases long
  | cons head later =>
    obtain ⟨id, entry, read, first, goes⟩ := first_accepted reached.udp at_ tx.view
    refine ⟨row, head, later, metas, octets, entry.accepted, at_, tx.view, ?_, goes⟩
    obtain ⟨_, ledger, _⟩ := reached.udp.ledger
    have queued := waiting_queued reached.udp records unowed slot
    obtain ⟨a, b, split, none_⟩ := reached.udp.order.oldest read first
    have waits_ {e : PublicUdpOrdinalEntry} (here : e ∈ m.accepted) :
        (e.accepted.slot = slot ∧ e.queued.isSome) ↔ e.place slot ≠ none := by
      unfold PublicUdpOrdinalEntry.place
      cases at_ : e.queued with
      | none => simp
      | some place =>
        rw [← (ledger.holds e here place at_).slot]
        by_cases same_ : place.slot = slot <;> simp [same_]
    rw [waits, split, List.filter_append, List.filter_eq_nil_iff.mpr fun e there => ?_, List.nil_append,
      List.filter_cons, ite_eq_left ?_] at queued
    · exact (List.cons.inj queued).1
    · exact decide_eq_true ((waits_ (List.mem_of_getElem? read)).mpr (first ▸ nofun))
    · rw [decide_eq_true_iff, waits_ (split ▸ List.mem_append_left _ there)]
      exact not_not_intro (List.filterMap_eq_nil_iff.mp none_ e there)

/-- **Where UDP asks for no poll now it was put off.** `Q` holds of the ends of the datagrams UDP put off at `now_`,
the time of its deferral, so it holds of those of the oldest one that waits. -/
theorem waiting_put_off {now_ : Nat} (reached : PublicReached p before m) (records : RecordsOf n m r)
    (unowed : before.sockets.udp.udp.send_error = none)
    (later : ∀ {wake}, udpLayerWake p.udp before.sockets = ok wake → 0 < wake.val)
    {Q : addresses.Address → addresses.Address → U8 → Prop}
    (put : PutOffOnly p.udp.fictionet_layer_udpmemoryMemoryInst now_ Q before.sockets.udp.udp)
    (current : before.sockets.udp.udp.deferred_at ≠ core.num.U64.MAX → before.sockets.udp.udp.deferred_at.val = now_)
    {x : Nat × Datagram} {others : List (Nat × Datagram)} (waits : waiting r slot = x :: others) :
    ∃ sent, x.2 = datagramOf sent ∧ Q sent.source sent.to_.remote.address 0#u8 := by
  obtain ⟨row, head, _, _, _, sent, at_, tx, is_, goes⟩ := waiting_first reached records unowed waits
  have ⟨rowCount, udpRows⟩ := And.intro reached.udp.carrier.table.rowCount p.storage.udpLayer.rows
  have waits : row.waiting ≠ 0#usize := fun none_ => (later (UdpLayerTop.wake_ready _ udpRows rowCount
    ⟨udp_row_inside udpRows rowCount at_, at_, queue_busy tx⟩ (by rw [none_, tx.len]; exact Nat.succ_pos _))).ne rfl
  have := put.oldest (current (put.timed _ _ at_ waits)) at_ tx waits
  rw [goes.source, goes.remote, goes.tos] at this
  exact ⟨sent, is_, this⟩

end StackAccept
