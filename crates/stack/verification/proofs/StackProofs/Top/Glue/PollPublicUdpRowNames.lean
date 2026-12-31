import StackProofs.Top.Glue.PollPublicUdpLifecycleCloseOutcome
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeEffect
import StackProofs.Top.Glue.PollPublicUdpCheckedBindEphemeral
import StackProofs.Top.Glue.PollNetTraceUdpSendSlice
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingApplicationNative
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceIngressReadNative
import UdpLayer.Top.BoundPort

/-! # What each call on UDP does to the address and the port its rows are bound to

`udpNameAt mem rows slot` is the address and the port of the row `slot`. A bind that is taken writes the
one of its row, a close takes it away, and every other call leaves all of them. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open Machines.Storage StackEffect StackEffect.StorageSliceVec
open fictionet_interface_datagrams_with_ports
open UdpLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

section Rows

variable {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr} {before after : Rows}

/-- The address and the port the row `slot` is bound to: none and 0 where nothing is bound. -/
def udpNameAt (mem : memory.Memory UM U P Rows Addr) (rows : Rows) (slot : Usize) :
    Result (Option addresses.Address × U16) := do
  let row ← mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows slot
  ok (row.elim (none, 0#u16) fun s => (s.address, s.port))

/-- The row holds `o`: its address and port are those of `o`. -/
theorem udpNameAt_of {rows : Rows} {slot : Usize} {o : Option (Socket U P)}
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows slot = ok o) :
    udpNameAt mem rows slot = ok (o.elim (none, 0#u16) fun s => (s.address, s.port)) := by
  simp [udpNameAt, read]

/-- One row was written: the others keep their names. -/
theorem udpNameAt_update {slot : Usize} {o : Option (Socket U P)}
    (wrote : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after slot = ok o)
    (other : ∀ j, j ≠ slot → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after j =
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row before j) :
    udpNameAt mem after = Function.update (udpNameAt mem before) slot
      (ok (o.elim (none, 0#u16) fun s => (s.address, s.port))) := by
  funext j
  by_cases here : j = slot
  · subst here; simp [udpNameAt, wrote]
  · simp [udpNameAt, other j here, here]

/-- One row was written, with its address and port as they were. -/
theorem udpNameAt_written {slot : Usize} {row next : Socket U P}
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row before slot = ok (some row))
    (wrote : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after slot = ok (some next))
    (other : ∀ j, j ≠ slot → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after j =
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row before j)
    (address : next.address = row.address) (port : next.port = row.port) :
    udpNameAt mem after = udpNameAt mem before := by
  have here : ok ((some next).elim (none, 0#u16) fun s => (s.address, s.port)) = udpNameAt mem before slot := by
    simp [udpNameAt, read, address, port]
  rw [udpNameAt_update wrote other, here, Function.update_eq_self]

theorem udpNameAt_same (same : ∀ j, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after j =
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row before j) : udpNameAt mem after = udpNameAt mem before := by
  funext j; simp only [udpNameAt, same j]

private theorem udpNameAt_each (law : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (some_ : ∀ i row, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row before i = ok (some row) →
      ∃ next, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i = ok (some next) ∧
        next.address = row.address ∧ next.port = row.port)
    (none_ : ∀ i, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row before i = ok none →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i = ok none ∨
        ∃ next, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i = ok (some next) ∧
          next.address = none ∧ next.port = 0#u16) :
    udpNameAt mem after = udpNameAt mem before := by
  funext i
  obtain ⟨o, _, read, _⟩ := law.1 before i
  cases o with
  | none =>
    rcases none_ i read with now | ⟨_, now, address, port⟩
    · simp [udpNameAt, read, now]
    · simp [udpNameAt, read, now, address, port]
  | some row =>
    obtain ⟨next, now, address, port⟩ := some_ i row read
    simp [udpNameAt, read, now, address, port]

theorem _root_.UdpLayerTop.UdpRowsAged.names (aged : UdpRowsAged mem before after)
    (law : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst) : udpNameAt mem after = udpNameAt mem before :=
  udpNameAt_each law (fun i row read =>
    let ⟨next, now, one⟩ := aged.some_ i row read
    ⟨next, now, one.address, one.port⟩) fun i read => .inl (aged.none_ i read)

end Rows

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp) (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)
variable {before after : sockets.udp.UdpSockets UM UE U P Rows Addr} {handle : sockets.UdpHandle}

theorem _root_.StackEffect.UdpRowReused.names {row next : Socket U P} (reused : UdpRowReused udp row next) :
    next.address = row.address ∧ next.port = row.port := by
  cases reused with
  | same | settled => exact ⟨rfl, rfl⟩
  | refit _ _ refit => rw [refit.is]; exact ⟨rfl, rfl⟩

theorem UdpTableAdded.names (added : UdpTableAdded udp before after) (law : RowsLawful (udpRowsOf udp)) :
    udpNameAt (udpMemOf udp) after.udp.rows = udpNameAt (udpMemOf udp) before.udp.rows :=
  udpNameAt_each law (fun i row read => (added.some_ i row read).imp fun _ next => ⟨next.1, next.2.names⟩) fun i read =>
    (added.none_ i read).imp_right fun ⟨_, next, now, _, _, fresh⟩ => ⟨next, now, fresh.nameless⟩

theorem UdpSendRoomCall.names {im : IpMemory} {st : stackOn! lm im} {len : Usize}
    {to_ : sockets.udp.UdpTo} {written : Slice U8} {answer : core.result.Result (Slice U8) sockets.udp.UdpSendError}
    (call : UdpSendRoomCall udp before st handle len to_ written answer after) :
    udpNameAt (udpMemOf udp) after.udp.rows = udpNameAt (udpMemOf udp) before.udp.rows := by
  cases call with
  | invalidHandle | noRow => rfl
  | ends _ _ _ kept | source _ _ _ _ kept | full _ _ _ _ kept => exact udpNameAt_same kept.rows.rows
  | room _ _ _ _ _ _ rows => exact udpNameAt_written rows.read rows.wrote rows.other rfl rfl

theorem UdpSendWrittenCall.names {im : IpMemory} {st : stackOn! lm im}
    {answer : core.result.Result Unit sockets.udp.UdpSendError}
    (call : UdpSendWrittenCall udp before st handle answer after) :
    udpNameAt (udpMemOf udp) after.udp.rows = udpNameAt (udpMemOf udp) before.udp.rows := by
  cases call with
  | invalidHandle => rfl
  | noRoom _ _ _ frame | noRow _ _ _ _ frame => rw [frame]
  | moved _ _ _ _ _ rows | refused _ _ _ _ _ rows => exact udpNameAt_same rows.rows
  | queued _ _ _ _ _ rows => exact udpNameAt_written rows.read rows.wrote rows.other rfl rfl

theorem udpSockets_send_slice_names {im : IpMemory} (storage : UdpStorageLaws (udpMemOf udp)) (entriesLaw : EntriesLaw udp)
    {i : ifaceOn! lm im} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {answer : core.result.Result Unit sockets.udp.UdpSendError}
    (ran : sockets.udp_calls.UdpSockets.send_slice udp lm.mem im.mem before i handle data to_ = ok (answer, after)) :
    udpNameAt (udpMemOf udp) after.udp.rows = udpNameAt (udpMemOf udp) before.udp.rows := by
  cases answer with
  | Ok _ =>
    obtain ⟨_, _, _, _, _, _, _, _, wrote⟩ := udpSockets_send_slice_pushed storage entriesLaw ran
    exact udpNameAt_written wrote.read wrote.written wrote.other wrote.address wrote.port
  | Err _ => exact udpNameAt_same (udp_send_slice_refused_of_run storage entriesLaw ran).2.1.rowEq

theorem UdpEndCall.names {TM TE B G C O : Type} {set next : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {answer : core.result.Result Unit sockets.InvalidHandle} (call : UdpEndCall udp set handle answer next) :
    udpNameAt (udpMemOf udp) next.udp.udp.rows = udpNameAt (udpMemOf udp) set.udp.udp.rows := by
  cases call with
  | invalidHandle | noRow => rfl
  | ended _ rows => exact udpNameAt_written rows.read rows.wrote rows.other rfl rfl

/-- A RECEIVE writes the receive queue of its row. -/
theorem UdpHeadFound.names {slot : Usize} {row : Socket U P} {back : Option (Socket U P) → Rows} {d : Meta}
    {rest : List Meta} {met : Slice Meta} {pay : Slice U8}
    (head : UdpHeadFound udp before handle slot row back d rest met pay)
    (law : RowsLawful (udpRowsOf udp)) (rx : Queue U P) :
    udpNameAt (udpMemOf udp) (udpRowPut before back { row with rx := rx }).udp.rows =
      udpNameAt (udpMemOf udp) before.udp.rows :=
  let write := UdpRowWritten.of_native law head.read head.access { row with rx := rx }
  udpNameAt_written write.read write.written write.other rfl rfl

theorem UdpNoHead.names {why : sockets.udp.UdpRecvError} (none_ : UdpNoHead udp before handle why after)
    (storage : UdpStorageLaws (udpMemOf udp)) :
    udpNameAt (udpMemOf udp) after.udp.rows = udpNameAt (udpMemOf udp) before.udp.rows :=
  udpNameAt_same (none_.same_rows storage).rowEq

/-- A bind that is refused binds nothing. -/
theorem udpSockets_bind_refused_names (law : RowsLawful (udpRowsOf udp)) {endpoint : sockets.ListenEndpoint}
    {why : sockets.udp.BindError}
    (ran : sockets.udp_calls.UdpSockets.bind udp before handle endpoint = ok (core.result.Result.Err why, after)) :
    udpNameAt (udpMemOf udp) after.udp.rows = udpNameAt (udpMemOf udp) before.udp.rows := by
  rcases udpSockets_checked_bind_refused_state law ran with rfl | ⟨_, _, rfl⟩ <;> rfl

/-- A bind the layer takes binds the one row to the port answered and the address asked for. -/
theorem udp_bind_at_names (law : RowsLawful (udpRowsOf udp)) {u next : Udp UM U P Rows Addr} {slot : Usize}
    {request : BindRequest} {port : ReceivePort}
    (ran : Udp.bind_at (udpMemOf udp) u slot request = ok (.Bound port, next)) :
    udpNameAt (udpMemOf udp) next.rows =
      Function.update (udpNameAt (udpMemOf udp) u.rows) slot (ok (request.address, port.port)) := by
  obtain ⟨row, now, onPort, onAddress⟩ := UdpLayerTop.bind_at_leaves _ law ran
  have other : ∀ j, j ≠ slot → (udpRowsOf udp).row next.rows j = (udpRowsOf udp).row u.rows j := by
    intro j apart
    cases (UdpLayerSim.bind_at_effect (udpMemOf udp) _ _ _ _ _).mp ran with
    | named _ _ _ _ _ write | drawn _ _ _ _ _ _ write =>
      cases write with
      | wrote place _ _ => exact ((law.2.1 _ _ _ _ place _).2 j).trans (ite_eq_right apart)
  simpa [onPort, onAddress] using udpNameAt_update now other

/-- A close that finds its socket leaves its row bound to nothing. -/
theorem udpSockets_close_names (storage : UdpStorageLaws (udpMemOf udp)) (entriesLaw : EntriesLaw udp)
    (memory : UdpMemoryLaws udp) {capacity : Usize}
    (table : UdpSocketOccupiedTable udp before capacity) (minted : handle.tag ≠ 0#u64)
    {answer : core.result.Result Unit sockets.InvalidHandle}
    (ran : sockets.udp_calls.UdpSockets.close udp before handle = ok (answer, after)) :
    match answer with
    | .Ok _ => ∃ slot : Usize, slot.val = handle.row.val ∧ udpNameAt (udpMemOf udp) after.udp.rows =
        Function.update (udpNameAt (udpMemOf udp) before.udp.rows) slot (ok (none, 0#u16))
    | .Err _ => udpNameAt (udpMemOf udp) after.udp.rows = udpNameAt (udpMemOf udp) before.udp.rows := by
  have closed := (udpSockets_close_outcome storage entriesLaw memory table minted ran).2
  cases answer with
  | Err => exact congrArg (udpNameAt (udpMemOf udp) ·.udp.rows) closed.2
  | Ok =>
    obtain ⟨slot, _, _, row, closed⟩ := closed
    obtain ⟨_, selected⟩ := udpSplitEntryAt_of_row_of closed.priorEntries closed.lookup
    refine ⟨slot, selected.row, ?_⟩
    cases row with
    | none => exact udpNameAt_update (o := none) (closed.none_ rfl) closed.others
    | some old =>
      obtain ⟨next, now, reused⟩ := closed.here old rfl
      simpa [reused.names, UdpQueue.closed] using udpNameAt_update now closed.others

#print axioms udpSockets_send_slice_names
#print axioms udp_bind_at_names
#print axioms udpSockets_close_names

end StackGlue.Poll
