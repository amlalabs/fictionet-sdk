import FictionetStack.Groups.sockets_tcp_data_TcpSockets_set_shown
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_shown_at
import StorageLaws
import Library

/-! `TcpSockets.shown_at` and `set_shown`, the one place proofs read them: how many ready octets
`peek_slice` showed a socket that are not taken yet, kept in its entry. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackEffect

variable {TM TE B G C O : Type} (tcp : sockets.TcpMemory TM TE B G C O)

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "EntriesRef" => tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
local notation "EntriesMut" => tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst

/-- `after` is `table` with the count of the entry at `slot`, if there is one, written `count`. -/
def TcpShownWritten (slot count : Usize) (table after : TcpSocks) : Prop :=
  ∃ entries back, (EntriesMut).as_mut table.entries = ok (entries, back) ∧
    after = { table with entries := back (entries.set_opt slot (entries[slot]?.map ({ · with shown := count }))) }

/-- `after` is `table`, or `table` with one count written. -/
def TcpShownMoved (slot : Usize) (table after : TcpSocks) : Prop :=
  after = table ∨ ∃ count, TcpShownWritten tcp slot count table after

/-- `after` is `table`, or `table` with one count written that is less by no more than `taken`. -/
def TcpShownLess (slot : Usize) (taken : Nat) (table after : TcpSocks) : Prop :=
  after = table ∨ ∃ shown count, sockets.tcp_data.TcpSockets.shown_at tcp table slot = ok shown ∧
    shown.val ≤ count.val + taken ∧ TcpShownWritten tcp slot count table after

variable {tcp}

theorem tcpSockets_set_shown_effect {slot count : Usize} {table after : TcpSocks} :
    sockets.tcp_data.TcpSockets.set_shown tcp table slot count = ok after ↔
      TcpShownWritten tcp slot count table after := by
  have get (entries : Slice sockets.TcpEntry) :
      core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) entries slot =
        ok (entries[slot]?, fun next => entries.set_opt slot next) := by
    unfold core.slice.Slice.get_mut core.slice.index.SliceIndexUsizeSlice; rfl
  unfold sockets.tcp_data.TcpSockets.set_shown
  constructor
  · intro run
    obtain ⟨⟨entries, back⟩, lent, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    rw [get, Std.bind_ok] at run
    simp only [uncurry_apply_pair] at run
    refine ⟨entries, back, lent, ?_⟩
    cases here : entries[slot]? <;> (rw [here] at run; exact (Library.ok_inj run).symm)
  · rintro ⟨entries, back, lent, rfl⟩
    rw [lent, Std.bind_ok]
    simp only [uncurry_apply_pair]
    rw [get, Std.bind_ok]
    simp only [uncurry_apply_pair]
    cases entries[slot]? <;> rfl

theorem tcpSockets_set_shown_returns (law : SliceLawful EntriesRef EntriesMut) (slot count : Usize) (table : TcpSocks) :
    ∃ after, TcpShownWritten tcp slot count table after := by
  obtain ⟨entries, back, _, lent, _⟩ := law table.entries
  exact ⟨_, entries, back, lent, rfl⟩

/-- The count in the entry at `slot`; zero where there is none. -/
theorem tcpSockets_shown_at_eq {slot : Usize} {table : TcpSocks} {entries : Slice sockets.TcpEntry}
    (read : (EntriesRef).as_ref table.entries = ok entries) :
    sockets.tcp_data.TcpSockets.shown_at tcp table slot = ok ((entries[slot]?.map (·.shown)).getD 0#usize) := by
  unfold sockets.tcp_data.TcpSockets.shown_at
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) entries slot =
      ok entries[slot]? := by
    unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice; rfl
  rw [read, Std.bind_ok, get, Std.bind_ok]
  cases entries[slot]? <;> rfl

theorem tcpSockets_shown_at_returns (law : SliceLawful EntriesRef EntriesMut) (slot : Usize) (table : TcpSocks) :
    ∃ shown, sockets.tcp_data.TcpSockets.shown_at tcp table slot = ok shown := by
  obtain ⟨_, _, read, _⟩ := law table.entries
  exact ⟨_, tcpSockets_shown_at_eq read⟩

/-- Only the entries are read. -/
theorem tcpSockets_shown_at_entries {slot : Usize} {one two : TcpSocks} (same : two.entries = one.entries) :
    sockets.tcp_data.TcpSockets.shown_at tcp two slot = sockets.tcp_data.TcpSockets.shown_at tcp one slot := by
  unfold sockets.tcp_data.TcpSockets.shown_at
  rw [same]

/-- Nothing but the entries changes. -/
theorem TcpShownWritten.frame {slot count : Usize} {table after : TcpSocks}
    (written : TcpShownWritten tcp slot count table after) : after = { table with entries := after.entries } := by
  obtain ⟨_, _, _, rfl⟩ := written; rfl

theorem TcpShownMoved.frame {slot : Usize} {table after : TcpSocks} (moved : TcpShownMoved tcp slot table after) :
    after = { table with entries := after.entries } := by
  obtain rfl | ⟨_, written⟩ := moved
  · rfl
  · exact written.frame

theorem TcpShownMoved.host {slot : Usize} {table after : TcpSocks} (moved : TcpShownMoved tcp slot table after) :
    after.host = table.host := by rw [moved.frame]

theorem TcpShownLess.moved {slot : Usize} {taken : Nat} {table after : TcpSocks}
    (less : TcpShownLess tcp slot taken table after) : TcpShownMoved tcp slot table after :=
  less.imp_right fun ⟨_, count, _, _, written⟩ => ⟨count, written⟩

#print axioms tcpSockets_set_shown_effect
#print axioms tcpSockets_shown_at_returns

end StackEffect
