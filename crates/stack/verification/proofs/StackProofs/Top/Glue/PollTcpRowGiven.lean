import StackProofs.Top.Glue.PollTcpRowsNumberedAdd
import StackProofs.Lemmas.TcpPlacesOf
import TcpLayer.Top.Calls.MemoryFitted
import TcpLayer.Top.Wake.SettleClears

/-! # The free row that `add` gives memory

No connection is on a free row, so TCP refuses it memory only for its size (`TcpRowFitted.unfit`), counts no name for it and
queues no reset (`TcpRowGiven.only_rows`), and leaves it with the memory (`TcpRowGiven.memory`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect (TcpRowFitted TcpRowGiven)
open StackEffect.StorageSliceVec (memoryPlaces)
open TcpLayerTopInv (SlotSome)
open Machines.Storage (RowsAgree)
open TcpProtoSpec.HostCalls (rowPlaces)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {m : PublicModel p} {larger fitted : p.TcpTable} {at_ : Usize}
  {places : sockets.layout.TcpPlaces} {found : Option Usize} {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O}
  {buffers : sockets.layout.TcpBuffers}

local notation "Mem" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

section
variable (live : TcpTableLive p m larger) (numbered : TcpRowsNumbered p.tcp larger)
include live numbered

/-- No connection is on a free row. -/
theorem free_row_unopened (free : sockets.tcp.TcpSockets.free p.tcp larger at_ = ok true) :
    ∃ row, SlotSome Mem larger.host at_ row ∧ TcpEffect.Unopened row := by
  obtain ⟨es, _, read, -⟩ := p.storage.tcpEntries larger.entries
  obtain ⟨_, again, whether⟩ := StackEffect.tcpSockets_free_iff (at_ := at_) read
  obtain ⟨e, here, state, -⟩ := whether.mp (Library.ok_inj (again.symm.trans free))
  obtain ⟨row, slot⟩ := numbered.seated.row es read at_ e here
  exact ⟨row, slot, live.unopened at_ row slot (numbered.free.entry read here state slot)⟩

/-- The row after the storage was asked: its memory is there, or it was refused. -/
private theorem asked_row (free : sockets.tcp.TcpSockets.free p.tcp larger at_ = ok true) {memory rows}
    (ran : p.tcp.row_memory larger.host.rows places = ok (memory, rows)) :
    (∃ row, SlotSome Mem { larger.host with rows } at_ row ∧ TcpEffect.Unopened row) ∧
      RowsAgree (Mem).fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst rows larger.host.rows ∧
      ∀ given, memory = some given →
        TcpLayerTopJoin.SettleSized Mem (fun _ => some given) (some (memoryPlaces places)) := by
  obtain ⟨_, _, brought, same, has, -⟩ := p.storage.tcpMemory.rowMemory larger.host.rows places
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (brought.symm.trans ran)
  obtain ⟨row, ⟨n, counted, inside, read⟩, unopened⟩ := free_row_unopened live numbered free
  exact ⟨⟨row, ⟨n, same.count.trans counted, inside, (same.row _).trans read⟩, unopened⟩, same,
    fun _ is => ⟨_, rfl, has _ is⟩⟩

/-- A free row got no memory: the storage refused it, or a buffer is too long. -/
theorem _root_.StackEffect.TcpRowFitted.unfit (free : sockets.tcp.TcpSockets.free p.tcp larger at_ = ok true)
    (fitted : TcpRowFitted p.tcp larger.host at_ places none host) :
    p.tcp.row_memory larger.host.rows places = ok (none, host.rows) ∨
      ¬ TcpLayerTopJoin.LengthsFit (some (memoryPlaces places)) := by
  generalize is : (none : Option Usize) = found at fitted
  cases fitted with
  | refused refused => exact .inl refused
  | @fits new _ did _ came refit =>
    cases did with
    | true => cases is
    | false =>
      obtain ⟨⟨_, slot, unopened⟩, -, sized⟩ := asked_row live numbered free came
      exact .inr fun fits => nomatch TcpLayerTopJoin.settle_unopened p.storage.tcpLayer
        (memoryOf := fun _ => some _) (sizes := some (memoryPlaces places)) refit (sized _ rfl) fits slot unopened

/-- The host counts no name for it, and queues no reset. -/
theorem _root_.StackEffect.TcpRowGiven.only_rows (given : TcpRowGiven p.tcp larger buffers found fitted) :
    fitted.host = { larger.host with rows := fitted.host.rows, prepared := fitted.host.prepared } := by
  cases given with
  | kept | full => rfl
  | @fitted at_ places _ _ _ free _ fit =>
    cases fit with
    | refused => rfl
    | fits came refit =>
      obtain ⟨⟨row, slot, unopened⟩, -⟩ := asked_row live numbered free came
      obtain ⟨_, _, is⟩ := (TcpTop.settle_clears p.storage.tcpLayer (slot.imp fun _ held => held.1)
        (fun _ again _ => .inl (TcpLayerTopJoin.SlotSome.unique slot again ▸ unopened.reset))
        (memoryOf := fun _ => some _) (sizes := some (memoryPlaces places)) refit).host
      rw [is]

/-- Where a row takes its memory at an open, it has what was asked for after it. -/
theorem _root_.StackEffect.TcpRowGiven.memory (given : TcpRowGiven p.tcp larger buffers (some at_) fitted)
    (gives : p.tcp.AT_OPEN = ok true) : ∃ places, sockets.layout.TcpPlaces.at_open buffers = ok places ∧
      rowPlaces Mem fitted.host.rows at_.val = memoryPlaces places := by
  generalize is : some at_ = found at given
  cases given with
  | kept keeps => cases Library.ok_inj (keeps.symm.trans gives)
  | full => cases is
  | @fitted _ places _ _ _ free asked fit =>
    subst is
    obtain rfl := fit.row rfl
    generalize is : some _ = found at fit
    cases fit with
    | refused => cases is
    | @fits _ _ did _ came refit =>
      cases did with
      | false => cases is
      | true =>
        obtain ⟨⟨row, slot, -⟩, -, sized⟩ := asked_row live numbered free came
        obtain ⟨_, _, _, _, read⟩ := (TcpLayerTopJoin.settle_seats p.storage.tcpLayer
          (memoryOf := fun _ => some _) (sizes := some (memoryPlaces places)) refit).row _ row slot
        exact ⟨places, asked, TcpTop.row_places_fitted p.storage.tcpLayer (memoryOf := fun _ => some _) (sized _ rfl) refit read⟩

/-- The row has memory after it, where one that keeps its own had some. -/
theorem _root_.StackEffect.TcpRowGiven.has_memory (given : TcpRowGiven p.tcp larger buffers (some at_) fitted)
    (free : sockets.tcp.TcpSockets.free p.tcp larger at_ = ok true)
    (filled : p.tcp.AT_OPEN = ok false → ∀ (i : Usize) row, SlotSome Mem larger.host i row →
      (rowPlaces Mem larger.host.rows i.val).HasMemory) : (rowPlaces Mem fitted.host.rows at_.val).HasMemory := by
  by_cases gives : p.tcp.AT_OPEN = ok true
  · obtain ⟨_, asked, is⟩ := given.memory live numbered gives
    obtain ⟨_, _, again, scoreboard, -⟩ := StackEffect.tcpPlaces_at_open buffers
    cases Library.ok_inj (asked.symm.trans again)
    exact is ▸ .inr (.inr ((Nat.succ_pos _).trans_eq scoreboard.symm))
  · cases given with
    | kept keeps =>
      obtain ⟨row, slot, -⟩ := free_row_unopened live numbered free
      exact filled keeps at_ row slot
    | fitted does => exact (gives does).elim

end

end StackGlue.Poll
