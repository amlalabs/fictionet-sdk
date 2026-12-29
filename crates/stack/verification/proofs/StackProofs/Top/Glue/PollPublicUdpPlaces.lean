import StackProofs.Top.Glue.PollNetTraceUdpSendSlice
import StackProofs.Top.Glue.PollPublicSocketObservationsUdpState
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeEffect

/-! # The places for entries of UDP's send queues

`UdpTxPlaces udp n table`: every send queue has `n`. No call on the table changes how many. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open Machines.Storage StackEffect.StorageSliceVec
open UdpLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "EntriesLaw" udp => SliceLawful
  (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp)
  (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)
variable {udp : sockets.UdpMemory UM UE U P Rows Addr} {n : Nat}
variable {before after : sockets.udp.UdpSockets UM UE U P Rows Addr} {handle : sockets.UdpHandle}

def UdpTxPlaces (udp : sockets.UdpMemory UM UE U P Rows Addr) (n : Nat) (table : UdpSocks) : Prop :=
  ∀ slot row, (udpRowsOf udp).row table.udp.rows slot = ok (some row) →
    ∃ metas, (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst.as_ref row.tx.meta = ok metas ∧ metas.length = n

/-- `after` has as many places for entries as `before`. -/
def UdpPlacesKept (mem : memory.Memory UM U P Rows Addr) (before after : Queue U P) : Prop :=
  ∀ metas, mem.coreconvertAsRefSelf_MetaSliceMetaInst.as_ref before.meta = ok metas →
    ∃ metas', mem.coreconvertAsRefSelf_MetaSliceMetaInst.as_ref after.meta = ok metas' ∧ metas'.length = metas.length

theorem UdpPlacesKept.of_meta {mem : memory.Memory UM U P Rows Addr} {q q' : Queue U P} (same : q'.meta = q.meta) :
    UdpPlacesKept mem q q' := fun metas read => ⟨metas, by rw [same]; exact read, rfl⟩

theorem UdpPlacesKept.of_aged {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem) {q q' : Queue U P}
    {es : List Meta} {met : Slice Meta} {pay : Slice U8} (view : UdpQueue.View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst q es met pay) (aged : UdpTxAged mem q q') : UdpPlacesKept mem q q' := by
  intro metas read
  obtain rfl := Library.ok_inj (view.hmeta.symm.trans read)
  obtain ⟨_, _, _, now, ⟨many, -⟩, -⟩ := aged.each (.of_chain storage.metas) (.of_chain storage.payload) view
  exact ⟨_, now.hmeta, many⟩

theorem UdpTxPlaces.of_rows (places : UdpTxPlaces udp n before) (rows : RowsLawful (udpRowsOf udp))
    (some_ : ∀ i row, (udpRowsOf udp).row before.udp.rows i = ok (some row) →
      ∃ next, (udpRowsOf udp).row after.udp.rows i = ok (some next) ∧ UdpPlacesKept (memOf udp) row.tx next.tx)
    (none_ : ∀ i, (udpRowsOf udp).row before.udp.rows i = ok none → (udpRowsOf udp).row after.udp.rows i = ok none ∨
      ∃ next, (udpRowsOf udp).row after.udp.rows i = ok (some next) ∧
        ∃ metas, (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst.as_ref next.tx.meta = ok metas ∧ metas.length = n) :
    UdpTxPlaces udp n after := by
  intro slot now read
  obtain ⟨old, _, was, -⟩ := rows.1 before.udp.rows slot
  cases old with
  | none =>
    rcases none_ _ was with none_ | ⟨_, next, held⟩
    · cases Library.ok_inj (read.symm.trans none_)
    · cases Library.ok_inj (read.symm.trans next); exact held
  | some row =>
    obtain ⟨_, next, kept⟩ := some_ _ _ was
    cases Library.ok_inj (read.symm.trans next)
    obtain ⟨metas, there, many⟩ := places _ _ was
    exact (kept metas there).imp fun _ held => ⟨held.1, held.2.trans many⟩

theorem UdpTxPlaces.steady (places : UdpTxPlaces udp n before) (storage : UdpStorageLaws (memOf udp))
    (read : UdpQueuesRead udp before) (kept : UdpTableSteady udp before after) : UdpTxPlaces udp n after :=
  places.of_rows storage.rows (fun i row held =>
    let ⟨next, now, aged⟩ := kept.some_ i row held
    let ⟨_, _, _, _, view⟩ := read i row held
    ⟨next, now, .of_aged storage view aged.tx⟩) fun i held => .inl (kept.none_ i held)

theorem UdpTxPlaces.same (places : UdpTxPlaces udp n before)
    (rows : ∀ i, (udpRowsOf udp).row after.udp.rows i = (udpRowsOf udp).row before.udp.rows i) :
    UdpTxPlaces udp n after := fun slot row read => places slot row ((rows slot).symm.trans read)

/-- One row is written. -/
theorem UdpTxPlaces.written (places : UdpTxPlaces udp n before) {slot : Usize} {row next : Socket U P}
    (wrote : UdpSplitRowWritten udp before.udp.rows after.udp.rows slot row next)
    (kept : UdpPlacesKept (memOf udp) row.tx next.tx) : UdpTxPlaces udp n after := by
  intro i now read
  by_cases is : i = slot
  · subst is
    cases Library.ok_inj (read.symm.trans wrote.wrote)
    obtain ⟨metas, there, many⟩ := places _ _ wrote.read
    exact (kept metas there).imp fun _ held => ⟨held.1, held.2.trans many⟩
  · exact places i now ((wrote.other i is).symm.trans read)

/-- One row is written, and keeps its send queue. -/
private theorem UdpTxPlaces.mapped (places : UdpTxPlaces udp n before) {slot : Usize} {old : Option (Socket U P)}
    {f : Socket U P → Socket U P} (was : (udpRowsOf udp).row before.udp.rows slot = ok old)
    (keeps : ∀ row, (f row).tx = row.tx)
    (rows : ∀ i, (udpRowsOf udp).row after.udp.rows i =
      if i = slot then ok (old.map f) else (udpRowsOf udp).row before.udp.rows i) : UdpTxPlaces udp n after := by
  intro i now read
  rw [rows] at read
  split at read
  · obtain ⟨row, rfl, rfl⟩ := Option.map_eq_some_iff.mp (Library.ok_inj read)
    rw [keeps]
    exact places slot row was
  · exact places i now read

theorem UdpTxPlaces.close (places : UdpTxPlaces udp n before) (rows : RowsLawful (udpRowsOf udp))
    (entriesLaw : EntriesLaw udp) {capacity : Usize} (table : UdpSocketOccupiedTable udp before capacity)
    (minted : handle.tag ≠ 0#u64) {answer : core.result.Result Unit sockets.InvalidHandle}
    (ran : sockets.udp_calls.UdpSockets.close udp before handle = ok (answer, after)) : UdpTxPlaces udp n after := by
  cases (udpSockets_close_native_exact rows entriesLaw table minted ran).1 with
  | refused _ same => rw [same]; exact places
  | closed _ _ _ _ marked settled =>
    have closing := places.mapped marked.priorRow (fun _ => by rfl) marked.rows
    cases settled with
    | kept _ same => rw [same]; exact closing
    | freed _ _ _ _ _ freed => exact closing.mapped ((marked.rows _).trans (ite_eq_left rfl)) (fun _ => by rfl) freed

/-- A new row has the places the table keeps for one. -/
theorem UdpTxPlaces.add (places : UdpTxPlaces udp n before) (rows : RowsLawful (udpRowsOf udp))
    (size : before.queue_entries.val = n) {more : Bool} (added : UdpTableAdded udp more before after) : UdpTxPlaces udp n after :=
  places.of_rows rows (fun i row read =>
    let ⟨next, now, one⟩ := added.some_ i row read
    let ⟨_, is⟩ := one.waiting
    ⟨next, now, .of_meta (by rw [is])⟩) fun i read =>
      (added.none_ i read).imp_right fun ⟨_, next, now, fresh⟩ =>
        let ⟨_, _, fit⟩ := fresh.queues
        ⟨next, now, _, fit.tx_meta, fit.tx_entries.trans size⟩

theorem UdpTxPlaces.sendSlice (places : UdpTxPlaces udp n before) (storage : UdpStorageLaws (memOf udp))
    (read : UdpQueuesRead udp before) {im : IpMemory} {st : stackOn! lm im} {data : Slice U8}
    {to_ : sockets.udp.UdpTo} {answer : core.result.Result Unit sockets.udp.UdpSendError}
    (call : UdpSendSliceCall udp before st handle data to_ answer after) : UdpTxPlaces udp n after := by
  cases call with
  | invalidHandle => exact places
  | refused _ _ _ frame => exact places.same fun _ => by rw [frame]
  | full _ _ _ _ _ mutRow _ frame => exact places.same (by rw [frame]; exact (udpSplitRowsSame_of_back storage.rows mutRow).rows)
  | queued _ _ _ push rows =>
    obtain ⟨_, _, _, _, view⟩ := read _ _ rows.read
    obtain ⟨_, _, ran, out⟩ := UdpLayerTop.push_joins _ _ _ _ (UdpLayerRfc.Lawful.of_chain storage.metas)
      (UdpLayerRfc.Lawful.of_chain storage.payload) view _ _ _ _ data
    cases Library.ok_inj (ran.symm.trans push)
    exact places.written rows out.places

theorem UdpTxPlaces.sendRoom (places : UdpTxPlaces udp n before) {im : IpMemory}
    {st : stackOn! lm im} {len : Usize} {to_ : sockets.udp.UdpTo} {written : Slice U8}
    {answer : core.result.Result (Slice U8) sockets.udp.UdpSendError}
    (call : UdpSendRoomCall udp before st handle len to_ written answer after) : UdpTxPlaces udp n after := by
  cases call with
  | invalidHandle | noRow => exact places
  | ends _ _ _ kept | source _ _ _ _ kept | full _ _ _ _ kept => exact places.same kept.rows.rows
  | room _ _ _ _ _ filled rows => exact places.written rows (.of_meta (congrArg (·.meta) filled.queue))

theorem UdpTxPlaces.sendWritten (places : UdpTxPlaces udp n before) (read : UdpQueuesRead udp before)
    {im : IpMemory} {st : stackOn! lm im} {answer : core.result.Result Unit sockets.udp.UdpSendError}
    (call : UdpSendWrittenCall udp before st handle answer after) : UdpTxPlaces udp n after := by
  cases call with
  | invalidHandle => exact places
  | noRoom _ _ _ frame | noRow _ _ _ _ frame => exact places.same fun _ => by rw [frame]
  | moved _ _ _ _ _ rows | refused _ _ _ _ _ rows => exact places.same rows.rows
  | queued _ _ _ _ appended rows =>
    obtain ⟨_, _, _, _, view⟩ := read _ _ rows.read
    obtain ⟨_, _, _, now, _, _, _, many, _⟩ := appended.view view
    refine places.written rows fun _ was => ⟨_, now.hmeta, ?_⟩
    rw [many, Library.ok_inj (was.symm.trans view.hmeta)]

#print axioms UdpTxPlaces.steady
#print axioms UdpTxPlaces.close
#print axioms UdpTxPlaces.add
#print axioms UdpTxPlaces.sendSlice
#print axioms UdpTxPlaces.sendRoom
#print axioms UdpTxPlaces.sendWritten

end StackGlue.Poll
