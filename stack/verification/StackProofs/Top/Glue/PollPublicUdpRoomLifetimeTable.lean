import StackProofs.Top.Glue.PollUdpSendLimits
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeFrame
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeCalls
import StackProofs.Top.Glue.PollPublicUdpLifecycleCloseNative
import StackProofs.Top.Glue.PollPublicUdpLifecycleAddScan
import UdpLayer.Effect.BindAt

/-! # What each public call on the UDP sockets does to the table

`bind`, `set_options`, `take_icmp_error`, `recv` and `recv_slice` are steady.
`send_slice` and `close` write the entry of their own handle, and `add` writes only
entries no handle names. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "rowsOf" udp => memory.Memory.fictionet_corelayerRowsSelf_RowsSocketInst (sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp)
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp) (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- One row written with its send queue aged and its binding kept, and nothing else of the table. -/
private theorem UdpSplitRowWritten.steady {before : UdpSocks} {after : Udp UM U P Rows Addr} {slot : Usize}
    {row next : Socket U P} (written : UdpSplitRowWritten udp before.udp.rows after.rows slot row next)
    (same_ : UdpRowSteady (memOf udp) row next) : UdpTableSteady udp before { before with udp := after } := by
  refine ⟨rfl, rfl, fun old h => ⟨old, h, rfl, fun _ e h => ⟨e, h, .inl rfl⟩⟩, written.count,
    fun i row' h => ?_, fun i h => ?_⟩
  · by_cases here : i = slot
    · subst here
      obtain rfl := Option.some.inj (Library.ok_inj (written.read.symm.trans h))
      exact ⟨next, written.wrote, same_⟩
    · exact ⟨row', (written.other i here).trans h, .refl _, fun _ => ⟨rfl, rfl, rfl⟩⟩
  · have other : i ≠ slot := by
      rintro rfl
      cases Library.ok_inj (written.read.symm.trans h)
    exact (written.other i other).trans h

/-- `bind` binds an unbound row. A bound one, such as a row with a room, is refused and
nothing changes. -/
theorem udpSockets_bind_steady (storage : UdpStorageLaws (memOf udp)) {before after : UdpSocks}
    {handle : sockets.UdpHandle} {endpoint : sockets.ListenEndpoint}
    {answer : core.result.Result Unit sockets.udp.BindError}
    (ran : sockets.udp_calls.UdpSockets.bind udp before handle endpoint = ok (answer, after)) :
    UdpTableSteady udp before after := by
  unfold sockets.udp_calls.UdpSockets.bind at ran
  obtain ⟨r, _, ran⟩ := Library.bind_ok_inv ran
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
          | missing read' => exact .of_rows rfl rfl rfl (by rw [← rows]; exact .missing storage.rows read')
          | @wrote back sock bound checked _ read' bind check =>
            rw [rows] at read'
            have written := udpSplitRowWritten_of_back storage.rows read' checked
            obtain rfl := Option.some.inj (Library.ok_inj (written.read.symm.trans read))
            have tx : UdpTxAged (memOf udp) sock.tx checked.tx := by
              have aged := (udpCheckSource_aged storage check).tx
              have same_ : bound.tx = sock.tx := by
                unfold Socket.bind at bind
                split at bind
                · rw [← (Prod.mk.inj (Library.ok_inj bind)).2]
                · obtain ⟨_, _, bind⟩ := Library.bind_ok_inv bind
                  rw [← (Prod.mk.inj (Library.ok_inj bind)).2]
              rw [same_] at aged; exact aged
            exact written.steady ⟨tx, fun h => absurd free h⟩
        cases (UdpLayerSim.bind_at_effect (memOf udp) _ _ _ _ _).1 bound with
        | invalid | missing | occupied | inUse => exact .refl _
        | noPort => exact .of_rows rfl rfl rfl (.refl _)
        | drawn _ _ _ _ _ _ write => exact wrote (u0 := UdpLayerSim.drewPort before.udp) rfl write
        | named _ _ _ _ _ write => exact wrote rfl write

/-- While a room stands, `bind` on its handle answers `InvalidState` and gives back the
very same table. -/
theorem UdpRoomLive.bind_refused {table : UdpSocks} {handle : sockets.UdpHandle} {slot : Usize} {row : Socket U P}
    {pending : sockets.udp.Pending} {written : Slice U8}
    (live : UdpRoomLive udp table handle slot row pending written) (endpoint : sockets.ListenEndpoint) :
    sockets.udp_calls.UdpSockets.bind udp table handle endpoint = ok (.Err .InvalidState, table) := by
  obtain ⟨_, selected, _⟩ := live.stands.entry
  have bound : (row.port != 0#u16) = true := bne_iff_ne.2 live.bound
  unfold sockets.udp_calls.UdpSockets.bind
  simp only [selected.selected, Std.bind_ok, live.stands.read, bound, ↓reduceIte]

/-- A row written back with another receive queue. -/
private theorem receive_steady (storage : UdpStorageLaws (memOf udp)) {before : UdpSocks} {slot : Usize}
    {row : Socket U P} {back : Option (Socket U P) → Rows}
    (mutable : (rowsOf udp).row_mut before.udp.rows slot = ok (some row, back)) (rx : Queue U P) :
    UdpTableSteady udp before { before with udp := { before.udp with rows := back (some { row with rx := rx }) } } :=
  UdpSplitRowWritten.steady (udpSplitRowWritten_of_back storage.rows mutable { row with rx := rx })
    ⟨.refl _, fun _ => ⟨rfl, rfl, rfl⟩⟩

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
      exact .of_rows rfl rfl rfl (.missing storage.rows mutable)
    | some row =>
      obtain ⟨front, _, ran⟩ := Library.bind_ok_inv ran
      cases front with
      | none => obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran); exact receive_steady storage mutable row.rx
      | some m =>
        obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
        exact receive_steady storage mutable _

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
      exact .of_rows rfl rfl rfl (.missing storage.rows mutable)
    | some row =>
      obtain ⟨front, _, ran⟩ := Library.bind_ok_inv ran
      cases front with
      | none =>
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Prod.mk.inj (Library.ok_inj ran)).2
        exact receive_steady storage mutable row.rx
      | some m =>
        obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
        split at ran
        · obtain ⟨rfl, _⟩ := Prod.mk.inj (Prod.mk.inj (Library.ok_inj ran)).2
          exact receive_steady storage mutable row.rx
        · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
          obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
          obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Prod.mk.inj (Library.ok_inj ran)).2
          exact receive_steady storage mutable _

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
theorem udpSockets_send_slice_fields (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {before after : UdpSocks} {handle : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {answer : core.result.Result Unit sockets.udp.UdpSendError}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_slice udp before st handle data to_ = ok (answer, after)) :
    after.set = before.set ∧ after.count = before.count ∧
      (rowsOf udp).count after.udp.rows = (rowsOf udp).count before.udp.rows := by
  unfold sockets.udp_calls.UdpSockets.send_slice at ran
  obtain ⟨r, named, ran⟩ := Library.bind_ok_inv ran
  cases r with
  | Err _ => obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran); exact ⟨rfl, rfl, rfl⟩
  | Ok slot =>
    dsimp only at ran
    obtain ⟨es, entriesBack, readEs, mutEs, keepEs⟩ := entriesLaw before.entries
    obtain ⟨entry, selected⟩ := udpSplitEntryAt_of_row_of readEs named
    obtain ⟨_, readEs', at_⟩ := selected.read
    obtain rfl := Library.ok_inj (readEs.symm.trans readEs')
    have here : es[slot]? = some entry := at_
    simp only [mutEs, core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair, here] at ran
    obtain ⟨o, rowBack, _, mutRow⟩ := storage.rows.1 before.udp.rows slot
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    rw [mutRow, Std.bind_ok] at ran
    simp only [uncurry_apply_pair] at ran
    cases o with
    | none =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
      rw [storage.rows.2.2.2 _ _ _ mutRow]
      exact ⟨rfl, rfl, rfl⟩
    | some row =>
      have counts := fun next => (udpSplitRowWritten_of_back storage.rows mutRow next).count
      obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨flow, _, ran⟩ := Library.bind_ok_inv ran
      cases flow with
      | Break residual =>
        obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
        exact ⟨rfl, rfl, counts _⟩
      | Continue ends =>
        obtain ⟨loc, rem, check⟩ := ends
        dsimp only at ran
        obtain ⟨c, _, ran⟩ := Library.bind_ok_inv ran
        split at ran
        rotate_left
        obtain ⟨u, _, ran⟩ := Library.bind_ok_inv ran
        split at ran
        · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
          exact ⟨rfl, rfl, counts _⟩
        all_goals
          obtain ⟨⟨taken, q⟩, _, ran⟩ := Library.bind_ok_inv ran
          simp only [uncurry_apply_pair] at ran
          split at ran <;>
            (obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran); exact ⟨rfl, rfl, counts _⟩)

/-- What `close` leaves: for a refused handle the table as it was, else an entry that
has no tag and no reservation, on its own row only. -/
inductive UdpCloseWritten (udp : sockets.UdpMemory UM UE U P Rows Addr) (before after : UdpSocks)
    (handle : sockets.UdpHandle) : Prop
  | refused (lookup : sockets.udp.UdpSockets.row_of udp before handle = ok (.Err ())) (same_ : after = before)
  | closed {slot : Usize} {entry next : sockets.UdpEntry} (selected : UdpSplitEntryAt udp before handle slot entry)
      (wrote : UdpSlotWritten udp slot entry next before after) (tag : next.tag = 0#u64)
      (none_ : next.pending.len = core.num.Usize.MAX) : UdpCloseWritten udp before after handle

theorem udpSockets_close_written (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {before after : UdpSocks} {handle : sockets.UdpHandle} {answer : core.result.Result Unit sockets.InvalidHandle}
    {capacity : Usize} (table : UdpSocketOccupiedTable udp before capacity) (minted : handle.tag ≠ 0#u64)
    (ran : sockets.udp_calls.UdpSockets.close udp before handle = ok (answer, after)) :
    UdpCloseWritten udp before after handle ∧ UdpSocketOccupiedTable udp after capacity := by
  obtain ⟨native, occupied⟩ := udpSockets_close_native_exact storage.rows entriesLaw table minted ran
  refine ⟨?_, occupied⟩
  cases native with
  | refused lookup same_ => exact .refused lookup same_
  | @closed mid slot entries entry oldRow lookup _ _ oldEntry marked settled _ =>
    obtain ⟨entry', selected⟩ := udpSplitEntryAt_of_row_of marked.priorEntries lookup
    obtain ⟨_, read', at_⟩ := selected.read
    obtain rfl := Library.ok_inj (marked.priorEntries.symm.trans read')
    obtain rfl := Option.some.inj (at_.symm.trans oldEntry)
    have none_ : sockets.udp.Pending.NONE.len = core.num.Usize.MAX := by simp only [sockets.udp.Pending.NONE]
    have inside := (List.getElem?_eq_some_iff.1 at_).1
    cases settled with
    | kept _ same_ =>
      subst same_
      refine .closed (next := udpClosingEntry entry') selected
        ⟨⟨entries, _, marked.priorEntries, marked.entriesRead, at_, ?_⟩,
          fun j h => (marked.rows j).trans (ite_eq_right h)⟩ rfl none_
      rw [Slice.set_opt_val_eq, udpList_set_opt]
    | freed _ _ _ read _ rows =>
      refine .closed (next := { udpClosingEntry entry' with state := .Free }) selected
        ⟨⟨entries, _, marked.priorEntries, read, at_, ?_⟩,
          fun j h => ((rows j).trans (ite_eq_right h)).trans ((marked.rows j).trans (ite_eq_right h))⟩ rfl none_
      rw [Slice.set_opt_val_eq, udpList_set_opt, Slice.set_opt_val_eq, udpList_set_opt, List.set_set]

end StackGlue.Poll
