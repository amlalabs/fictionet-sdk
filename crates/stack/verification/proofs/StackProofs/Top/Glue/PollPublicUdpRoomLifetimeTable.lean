import StackProofs.Top.Glue.UdpSendSliceCall
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeCalls
import StackProofs.Top.Glue.PollPublicUdpFreeBare
import UdpLayer.Effect.BindAt
import UdpLayer.Top.SocketSizes

/-! # What each public call on the UDP sockets does to the table

`bind`, `set_options`, `take_icmp_error`, `recv` and `recv_slice` are steady.
`send_slice` and `close` write the entry of their own handle, and `add` writes only
entries no handle names. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open Machines.Storage StackEffect.StorageSliceVec
open UdpLayerTop StackEffect

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "rowsOf" udp => memory.Memory.fictionet_corelayerRowsSelf_RowsSocketInst (sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp)
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp) (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- One row written with its send queue aged and its binding kept, and nothing else of the table. -/
theorem UdpSplitRowWritten.steady {before : UdpSocks} {after : Udp UM U P Rows Addr} {slot : Usize}
    {row next : Socket U P} (written : UdpSplitRowWritten udp before.udp.rows after.rows slot row next)
    (same_ : UdpRowSteady (memOf udp) row next)
    (names : row.port = 0#u16 → next.port ≠ 0#u16 → ∀ entries e,
      (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp).as_ref before.entries = ok entries →
        entries.val[slot.val]? = some e → e.tag ≠ 0#u64) :
    UdpTableSteady udp before { before with udp := after } := by
  refine ⟨rfl, rfl, rfl, fun old h => ⟨old, h, rfl, fun _ e h => ⟨e, h, .inl rfl⟩⟩, written.count,
    fun i row' h => ?_, fun i h => ?_, fun i row' next' was now free bound => ?_⟩
  · by_cases here : i = slot
    · subst here
      obtain rfl := Option.some.inj (Library.ok_inj (written.read.symm.trans h))
      exact ⟨next, written.wrote, same_⟩
    · exact ⟨row', (written.other i here).trans h, .refl _, fun _ _ => .refl _, fun _ => ⟨rfl, rfl, rfl⟩⟩
  · have other : i ≠ slot := by
      rintro rfl
      cases Library.ok_inj (written.read.symm.trans h)
    exact (written.other i other).trans h
  · by_cases here : i = slot
    · subst here
      cases Library.ok_inj (written.read.symm.trans was)
      cases Library.ok_inj (written.wrote.symm.trans now)
      exact names free bound
    · cases Library.ok_inj (was.symm.trans ((written.other i here).symm.trans now))
      exact absurd free bound

/-- `bind` binds an unbound row. A bound one, such as a row with a room, is refused and
nothing changes. -/
theorem udpSockets_bind_steady (storage : UdpStorageLaws (memOf udp)) {before after : UdpSocks}
    {handle : sockets.UdpHandle} {endpoint : sockets.ListenEndpoint}
    {answer : core.result.Result Unit sockets.udp.BindError} (minted : handle.tag ≠ 0#u64)
    (ran : sockets.udp_calls.UdpSockets.bind udp before handle endpoint = ok (answer, after)) :
    UdpTableSteady udp before after := by
  unfold sockets.udp_calls.UdpSockets.bind at ran
  obtain ⟨r, selected, ran⟩ := Library.bind_ok_inv ran
  cases r with
  | Err _ => obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran); exact .refl _
  | Ok slot =>
    dsimp only at ran
    obtain ⟨o, read, ran⟩ := Library.bind_ok_inv ran
    cases o with
    | none => obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran); exact .refl _
    | some row =>
      dsimp only at ran
      split at ran
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran); exact .refl _
      · rename_i unbound
        have free : row.port = 0#u16 := by
          by_contra h
          exact unbound (bne_iff_ne.2 h)
        obtain ⟨⟨outcome, u⟩, bound, ran⟩ := Library.bind_ok_inv ran
        simp only [uncurry_apply_pair] at ran
        have same_ : after = { before with udp := u } := by
          cases outcome with
          | Bound _ => exact (Prod.mk.inj (Library.ok_inj ran)).2.symm
          | Refused why => cases why <;> exact (Prod.mk.inj (Library.ok_inj ran)).2.symm
        subst same_
        have wrote : ∀ {u0 : Udp UM U P Rows Addr} {req outcome} {u' : Udp UM U P Rows Addr},
            u0.rows = before.udp.rows → UdpLayerSim.BindRowRun (memOf udp) u0 slot req outcome u' →
            UdpTableSteady udp before { before with udp := u' } := by
          intro u0 req outcome u' rows run
          cases run with
          | missing read' => exact .of_rows rfl rfl rfl (by rw [← rows]; exact .write storage.rows read' .none)
          | @wrote back sock bound checked _ read' bind check =>
            rw [rows] at read'
            have written := udpSplitRowWritten_of_back storage.rows read' checked
            obtain rfl := Option.some.inj (Library.ok_inj (written.read.symm.trans read))
            have ⟨tx, rx⟩ : bound.tx = sock.tx ∧ bound.rx = sock.rx := by
              unfold Socket.bind at bind
              split at bind
              · rw [← (Prod.mk.inj (Library.ok_inj bind)).2]; exact ⟨rfl, rfl⟩
              · obtain ⟨_, _, bind⟩ := Library.bind_ok_inv bind
                rw [← (Prod.mk.inj (Library.ok_inj bind)).2]; exact ⟨rfl, rfl⟩
            have polled := UdpRowPolled.checked check
            refine written.steady ⟨tx ▸ polled.tx, rx ▸ polled.rxSizes, fun h => absurd free h⟩ fun _ _ entries e readEntries here => ?_
            obtain ⟨_, chosen⟩ := udpSplitEntryAt_of_row_of readEntries selected
            obtain ⟨_, again, at_⟩ := chosen.read
            cases Library.ok_inj (readEntries.symm.trans again)
            cases Option.some.inj (here.symm.trans at_)
            exact chosen.tag ▸ minted
        cases (UdpLayerSim.bind_at_effect (memOf udp) _ _ _ _ _).1 bound with
        | invalid | missing | occupied | inUse => exact .refl _
        | noPort => exact .of_rows rfl rfl rfl (.refl _)
        | drawn _ _ _ _ _ _ write => exact wrote (u0 := UdpLayerSim.drewPort before.udp) rfl write
        | named _ _ _ _ _ write => exact wrote rfl write

/-- A row written back with a receive queue of the same size. -/
theorem udpReceive_steady (storage : UdpStorageLaws (memOf udp)) {before : UdpSocks} {slot : Usize}
    {row : Socket U P} {back : Option (Socket U P) → Rows}
    (mutable : (rowsOf udp).row_mut before.udp.rows slot = ok (some row, back)) (rx : Queue U P)
    (sizes : UdpQueue.SameSizes (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.rx rx) :
    UdpTableSteady udp before { before with udp := { before.udp with rows := back (some { row with rx := rx }) } } :=
  UdpSplitRowWritten.steady (udpSplitRowWritten_of_back storage.rows mutable { row with rx := rx })
    ⟨.refl _, fun _ _ => sizes, fun _ => ⟨rfl, rfl, rfl⟩⟩ fun free bound => absurd free bound

theorem udpSockets_recv_steady (storage : UdpStorageLaws (memOf udp)) {before after : UdpSocks}
    {handle : sockets.UdpHandle} {answer : core.result.Result (Slice U8 × sockets.udp.UdpTo) sockets.udp.UdpRecvError}
    (ran : sockets.udp_calls.UdpSockets.recv udp before handle = ok (answer, after)) :
    UdpTableSteady udp before after := by
  unfold sockets.udp_calls.UdpSockets.recv at ran
  obtain ⟨r, _, ran⟩ := Library.bind_ok_inv ran
  cases r with
  | Err _ => obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran); exact .refl _
  | Ok slot =>
    dsimp only at ran
    obtain ⟨⟨o, back⟩, mutable, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    cases o with
    | none =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
      exact .of_rows rfl rfl rfl (.write storage.rows mutable .none)
    | some row =>
      obtain ⟨front, _, ran⟩ := Library.bind_ok_inv ran
      cases front with
      | none => obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran); exact udpReceive_steady storage mutable row.rx (.refl _)
      | some m =>
        obtain ⟨_, popped, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
        exact udpReceive_steady storage mutable _ (UdpLayerSim.SameMemory.popped popped).rx

theorem udpSockets_recv_slice_steady (storage : UdpStorageLaws (memOf udp)) {before after : UdpSocks}
    {handle : sockets.UdpHandle} {out out' : Slice U8}
    {answer : core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError}
    (ran : sockets.udp_calls.UdpSockets.recv_slice udp before handle out = ok (answer, after, out')) :
    UdpTableSteady udp before after := by
  unfold sockets.udp_calls.UdpSockets.recv_slice at ran
  obtain ⟨r, _, ran⟩ := Library.bind_ok_inv ran
  cases r with
  | Err _ => obtain ⟨rfl, _⟩ := Prod.mk.inj (Prod.mk.inj (Library.ok_inj ran)).2; exact .refl _
  | Ok slot =>
    dsimp only at ran
    obtain ⟨⟨o, back⟩, mutable, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    cases o with
    | none =>
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Prod.mk.inj (Library.ok_inj ran)).2
      exact .of_rows rfl rfl rfl (.write storage.rows mutable .none)
    | some row =>
      obtain ⟨front, _, ran⟩ := Library.bind_ok_inv ran
      cases front with
      | none =>
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Prod.mk.inj (Library.ok_inj ran)).2
        exact udpReceive_steady storage mutable row.rx (.refl _)
      | some m =>
        obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
        split at ran
        · obtain ⟨rfl, _⟩ := Prod.mk.inj (Prod.mk.inj (Library.ok_inj ran)).2
          exact udpReceive_steady storage mutable row.rx (.refl _)
        · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
          obtain ⟨_, popped, ran⟩ := Library.bind_ok_inv ran
          obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Prod.mk.inj (Library.ok_inj ran)).2
          exact udpReceive_steady storage mutable _ (UdpLayerSim.SameMemory.popped popped).rx

theorem udpSockets_set_options_steady (entriesLaw : EntriesLaw udp) {before after : UdpSocks}
    {handle : sockets.UdpHandle} {options : sockets.udp.UdpOptions}
    {answer : core.result.Result Unit sockets.udp.UdpOptionsError} {capacity : Usize}
    (table : UdpSocketOccupiedTable udp before capacity) (minted : handle.tag ≠ 0#u64)
    (ran : sockets.udp_calls.UdpSockets.set_options udp before handle options = ok (answer, after)) :
    UdpTableSteady udp before after := by
  unfold sockets.udp_calls.UdpSockets.set_options at ran
  obtain ⟨r, named, ran⟩ := Library.bind_ok_inv ran
  cases r with
  | Err _ => obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran); exact .refl _
  | Ok slot =>
    dsimp only at ran
    obtain ⟨⟨hop, b⟩, _, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    split at ran
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran); exact .refl _
    · obtain ⟨es, back, readEs, mutEs, keepEs⟩ := entriesLaw before.entries
      obtain ⟨entry, selected⟩ := udpSplitEntryAt_of_row_of readEs named
      obtain ⟨_, readEs', at_⟩ := selected.read
      obtain rfl := Library.ok_inj (readEs.symm.trans readEs')
      have here : es[slot]? = some entry := at_
      simp only [mutEs, core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair, here] at ran
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
      have state := selected.named table minted
      exact UdpSplitEntryWritten.steady (udpSplitEntryWritten_of_back readEs keepEs at_ _)
        (.inr ⟨state, state, rfl, rfl, rfl⟩) rfl rfl (.refl _)

theorem udpSockets_take_error_steady (entriesLaw : EntriesLaw udp) {before after : UdpSocks}
    {handle : sockets.UdpHandle}
    {answer : core.result.Result (Option sockets.udp.UdpError) sockets.InvalidHandle}
    {capacity : Usize} (table : UdpSocketOccupiedTable udp before capacity) (minted : handle.tag ≠ 0#u64)
    (ran : sockets.udp_calls.UdpSockets.take_error udp before handle = ok (answer, after)) :
    UdpTableSteady udp before after := by
  unfold sockets.udp_calls.UdpSockets.take_error at ran
  obtain ⟨r, named, ran⟩ := Library.bind_ok_inv ran
  cases r with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
    exact .refl _
  | Ok slot =>
    obtain ⟨es, back, readEs, mutEs, keepEs⟩ := entriesLaw before.entries
    obtain ⟨entry, selected⟩ := udpSplitEntryAt_of_row_of readEs named
    obtain ⟨_, readEs', at_⟩ := selected.read
    obtain rfl := Library.ok_inj (readEs.symm.trans readEs')
    have here : es[slot]? = some entry := at_
    simp only [core.result.Result.Insts.CoreOpsTry.branch, mutEs, core.slice.Slice.get_mut, Std.bind_ok,
      uncurry_apply_pair, here] at ran
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
    have state := selected.named table minted
    exact UdpSplitEntryWritten.steady (udpSplitEntryWritten_of_back readEs keepEs at_ _)
      (.inr ⟨state, state, rfl, rfl, rfl⟩) rfl rfl (.refl _)

/-- What `send_slice` leaves of the table beside the rows and the entries. -/
theorem udpSockets_send_slice_fields {im : IpMemory} (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {before after : UdpSocks} {handle : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {answer : core.result.Result Unit sockets.udp.UdpSendError}
    {i : ifaceOn! lm im}
    (ran : sockets.udp_calls.UdpSockets.send_slice udp lm.mem im.mem before i handle data to_ = ok (answer, after)) :
    after.set = before.set ∧ after.count = before.count ∧ after.leaving = before.leaving ∧
      (rowsOf udp).count after.udp.rows = (rowsOf udp).count before.udp.rows := by
  cases udpSockets_send_slice_call storage.rows entriesLaw ran with
  | invalidHandle => exact ⟨rfl, rfl, rfl, rfl⟩
  | refused _ _ _ frame => rw [frame]; exact ⟨rfl, rfl, rfl, rfl⟩
  | full _ _ _ _ _ mutRow _ frame =>
    rw [frame]; exact ⟨rfl, rfl, rfl, (udpSplitRowsSame_of_back storage.rows mutRow).count⟩
  | queued _ _ _ _ rows _ frame => rw [frame]; exact ⟨rfl, rfl, rfl, rows.count⟩

/-- What `close` leaves: for a refused handle the table as it was, else an entry that
has no tag and no reservation, on its own row only. -/
inductive UdpCloseWritten (udp : sockets.UdpMemory UM UE U P Rows Addr) (before after : UdpSocks)
    (handle : sockets.UdpHandle) : core.result.Result Unit sockets.InvalidHandle → Prop
  | refused (lookup : sockets.udp.UdpSockets.row_of udp before handle = ok (.Err ())) (same_ : after = before) :
      UdpCloseWritten udp before after handle (.Err ())
  | closed {slot : Usize} {entry next : sockets.UdpEntry} (selected : UdpSplitEntryAt udp before handle slot entry)
      (wrote : UdpSlotWritten udp slot entry next before after) (tag : next.tag = 0#u64)
      (none_ : next.pending.len = core.num.Usize.MAX) (bare : UdpFreeBare udp before → UdpFreeBare udp after) :
      UdpCloseWritten udp before after handle (.Ok ())

theorem udpSockets_close_written (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    (memory : UdpMemoryLaws udp) {before after : UdpSocks} {handle : sockets.UdpHandle}
    {answer : core.result.Result Unit sockets.InvalidHandle} {capacity : Usize} (table : UdpSocketOccupiedTable udp before capacity) (minted : handle.tag ≠ 0#u64)
    (ran : sockets.udp_calls.UdpSockets.close udp before handle = ok (answer, after)) :
    UdpCloseWritten udp before after handle answer ∧ UdpSocketOccupiedTable udp after capacity := by
  obtain ⟨occupied, closed⟩ := udpSockets_close_outcome storage entriesLaw memory table minted ran
  refine ⟨?_, occupied⟩
  cases answer with
  | Err => exact .refused closed.1 closed.2
  | Ok =>
    obtain ⟨slot, entries, entry, row, closed⟩ := closed
    obtain ⟨_, selected⟩ := udpSplitEntryAt_of_row_of closed.priorEntries closed.lookup
    obtain ⟨_, again, at_⟩ := selected.read
    cases Library.ok_inj (closed.priorEntries.symm.trans again)
    cases Option.some.inj (closed.selected.symm.trans at_)
    refine .closed (next := udpRemovedEntry entry row) selected ⟨⟨entries, _, closed.priorEntries, closed.entriesAfter, at_, ?_⟩, closed.others⟩ rfl ?_ closed.bare
    · rw [Slice.set_opt_val_eq, list_set_opt_some]
    · simp only [udpRemovedEntry, sockets.udp.Pending.NONE]

end StackGlue.Poll
