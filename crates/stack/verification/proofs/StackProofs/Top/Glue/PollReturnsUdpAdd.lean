import StackProofs.Lemmas.OwnedSocketSetNew
import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollPublicUdpLifecycleStorage
import StackProofs.Top.Glue.PollPublicUdpTableAdd
import StackProofs.Top.Glue.PollReturnsAsk
import UdpLayer.Top.RefitRow

/-! # `add_udp` returns

The table counts the entries in use. So where an entry is free the count is below the number of entries, and one more
fits. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect UdpLayerTop
open StackEffect.StorageSliceVec (UdpMemoryLaws UdpStorageLaws)
open fictionet_layer_udp.memory (QueueSizes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
variable {table : sockets.udp.UdpSockets UM UE U P Rows Addr} {capacity at_ : Usize}

/-- A free row takes a name. -/
private theorem name_returns (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) (occupied : UdpSocketOccupiedTable udp table capacity)
    (free : UdpRowFree udp table at_) : ∃ r, sockets.udp.UdpSockets.name udp table at_ = ok r := by
  obtain ⟨entries, read, -, used, -⟩ := occupied.backing
  obtain ⟨_, e, again, here, state, young⟩ := free.entry
  cases Library.ok_inj (read.symm.trans again)
  obtain ⟨_, _, again, lent, -⟩ := entriesLaw table.entries
  cases Library.ok_inj (read.symm.trans again)
  have room : table.count.val < entries.val.length := by
    refine used ▸ Nat.lt_of_le_of_ne List.countP_le_length fun all => ?_
    have := List.countP_eq_length.mp all e (List.mem_of_getElem? ((slice_getElem?_eq_val ..).symm.trans here))
    simp [udpEntryOccupied, state] at this
  obtain ⟨count, counts, -⟩ := Library.ok_of_spec (Usize.add_spec (x := table.count) (y := 1#usize)
    (Nat.le_trans room entries.property))
  obtain ⟨generation, ages, -⟩ := Library.ok_of_spec (U32.add_spec (x := e.generation) (y := 1#u32) (by
    have young : e.generation.val < core.num.U32.MAX.val := young
    simp only [core.num.U32.MAX, U32.rMax] at young
    scalar_tac))
  obtain ⟨tag, tagged⟩ := tag_of_exists table.set generation
  obtain ⟨row, width, -⟩ := row_u32_answers at_
  unfold sockets.udp.UdpSockets.name
  simp only [lent, core.slice.Slice.get_mut, here, width, ages, tagged, counts, Std.bind_ok, uncurry_apply_pair]
  cases row <;> exact ⟨_, rfl⟩

variable (layer : UdpStorageLaws (udpMemOf udp)) (memory : UdpMemoryLaws udp)
include layer memory

/-- A row is given queues, or none. -/
private theorem fits_returns (table : UdpSocks) (at_ : Usize) (sizes : QueueSizes) : ∃ given rows,
    udp.row_memory table.udp.rows sizes = ok (given, rows) ∧ ∀ new, given = some new →
      ∃ did host, Udp.refit (udpMemOf udp) { table.udp with rows } at_ new = ok (did, host) := by
  obtain ⟨given, rows, brought, -⟩ := memory.rowMemory table.udp.rows sizes
  exact ⟨given, rows, brought, fun new _ =>
    UdpLayerTop.refit_answers layer.metas layer.payload layer.rows { table.udp with rows } at_ new⟩

/-- What is left of `fitted_row` once it has its row, whose queues are `given`. -/
local macro "row_fits " given:term : tactic => `(tactic| (
  obtain ⟨new, _, brought, fits⟩ := $given
  simp only [brought, Std.bind_ok, uncurry_apply_pair]
  cases new with
  | none => exact ⟨_, _, rfl⟩
  | some new =>
    obtain ⟨did, _, refit⟩ := fits new rfl
    simp only [refit, Std.bind_ok, uncurry_apply_pair]
    cases did <;> exact ⟨_, _, rfl⟩))

private theorem fitted_row_returns (occupied : UdpSocketOccupiedTable udp table capacity) (sizes : QueueSizes) :
    ∃ found after, sockets.udp.UdpSockets.fitted_row udp table sizes = ok (found, after) := by
  obtain ⟨_, read, -⟩ := occupied.backing
  obtain ⟨found, looked, -⟩ := udpSockets_free_row_spec (least := .NONE)
    (queue_sizes_answers _ layer.metas layer.payload layer.rows table.udp) occupied.rowCount read
  have rows : sockets.udp.UdpSockets.rows udp table = ok capacity := occupied.rowCount
  simp only [sockets.udp.UdpSockets.fitted_row, rows, looked, Std.bind_ok]
  cases found with
  | none =>
    obtain ⟨more, larger, ran, -⟩ := udpSockets_grow_exact layer.rows memory occupied.rowCount
    simp only [ran, Std.bind_ok, uncurry_apply_pair]
    cases more with
    | false => exact ⟨_, _, rfl⟩
    | true =>
      simp only [↓reduceIte]
      row_fits fits_returns layer memory larger capacity sizes
  | some at_ => row_fits fits_returns layer memory table at_ sizes

theorem udpSockets_add_returns (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) (occupied : UdpSocketOccupiedTable udp table capacity)
    (buffers : sockets.layout.UdpBuffers) : ∃ r, sockets.udp.UdpSockets.add udp table buffers = ok r := by
  obtain ⟨fits, asked, whether⟩ := sizes_fit_iff ⟨buffers.datagrams, buffers.bytes⟩
  simp only [sockets.udp.UdpSockets.add, sockets.layout.queue_sizes, asked, Std.bind_ok]
  cases fits with
  | false => exact ⟨_, rfl⟩
  | true =>
    obtain ⟨swept, sweeps, occupied⟩ : ∃ swept, (if table.leaving > 0#usize then
        sockets.udp.UdpSockets.sweep_leaving udp table else ok table) = ok swept ∧
          UdpSocketOccupiedTable udp swept capacity := by
      split
      · obtain ⟨swept, ran, -, -, occupied, -⟩ := udpSockets_sweep_leaving_table layer entriesLaw memory occupied
        exact ⟨swept, ran, occupied⟩
      · exact ⟨table, rfl, occupied⟩
    obtain ⟨atOpen, gives⟩ := memory.atOpen
    obtain ⟨found, after, looked, ran⟩ : ∃ found after, (if atOpen then do
        let (found, after) ← sockets.udp.UdpSockets.fitted_row udp swept ⟨buffers.datagrams, buffers.bytes⟩
        ok (after, found)
      else do
        let found ← sockets.udp.UdpSockets.free_row udp swept ⟨buffers.datagrams, buffers.bytes⟩
        ok (swept, found)) = ok (after, found) ∧
        UdpRowFound udp swept ⟨buffers.datagrams, buffers.bytes⟩ found after := by
      cases atOpen with
      | true =>
        obtain ⟨found, after, fitted⟩ := fitted_row_returns layer memory occupied ⟨buffers.datagrams, buffers.bytes⟩
        exact ⟨found, after, by simp [fitted], udpSockets_fitted_row_ran gives fitted⟩
      | false =>
        obtain ⟨_, read, -⟩ := occupied.backing
        obtain ⟨found, looked, -⟩ := udpSockets_free_row_spec (least := ⟨buffers.datagrams, buffers.bytes⟩)
          (queue_sizes_answers _ layer.metas layer.payload layer.rows swept.udp) occupied.rowCount read
        exact ⟨found, swept, by simp [looked], .kept gives looked⟩
    obtain ⟨-, ⟨_, occupied⟩, ready⟩ := ran.ready layer memory occupied (whether.mp rfl).2
    simp only [↓reduceIte, sweeps, gives, looked, Std.bind_ok, uncurry_apply_pair]
    cases found with
    | none => exact ⟨_, rfl⟩
    | some => exact name_returns entriesLaw occupied ready

omit layer memory

variable {p : PublicProfile} {before : p.State} {model : PublicModel p}

theorem PublicReached.addUdp_returns (reached : PublicReached p before model) (buffers : sockets.layout.UdpBuffers) :
    (PublicAsk.addUdp buffers : PublicAsk p).Returns before := by
  obtain ⟨⟨answer, table⟩, run⟩ := udpSockets_add_returns p.storage.udpLayer p.storage.udpMemory p.storage.udpEntries
    reached.udp.carrier.table buffers
  exact ⟨answer, { before.sockets with udp := table }, by
    simp only [sockets.SocketSet.add_udp, run, Std.bind_ok, uncurry_apply_pair]⟩

#print axioms PublicReached.addUdp_returns

end StackGlue.Poll
