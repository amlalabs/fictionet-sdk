import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeFrame
import StackProofs.Top.Glue.PollPublicUdpTableAdd
import StackProofs.Top.Glue.UdpOptionsFit

/-! # An open, the end of a poll, and the rooms of the UDP sockets

They write only entries no handle names: closed sockets with nothing left to send leave their rows, and a new one gets a
name. Full or not, every room stands. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect.StorageSliceVec
open UdpLayerTop StackEffect

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "rowsOf" udp => memory.Memory.fictionet_corelayerRowsSelf_RowsSocketInst (sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp)
local notation "entriesOf" udp => sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp) (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- Only an entry that no handle names is written. What it holds then is no reservation, or the one it held. A new one
holds none. Its options are the ones it had, or whole words. -/
inductive UdpEntryAdded : Option sockets.UdpEntry → Option sockets.UdpEntry → Prop
  | same (e) : UdpEntryAdded e e
  | written {e e'} (unnamed : e.state ≠ .Named)
      (room : e'.pending.len = core.num.Usize.MAX ∨ e'.tag = e.tag ∧ e'.pending = e.pending)
      (words : OptionsCounted e'.ip_options ∨ e'.ip_options = e.ip_options) : UdpEntryAdded (some e) (some e')
  | new {e} (none_ : e.pending.len = core.num.Usize.MAX) (words : OptionsCounted e.ip_options) : UdpEntryAdded none (some e)

theorem _root_.StackEffect.UdpEntryFreed.added {before after} (freed : UdpEntryFreed before after) :
    UdpEntryAdded before after := by
  cases freed with
  | same => exact .same _
  | left leaving => exact .written (by simp [leaving]) (.inr ⟨rfl, rfl⟩) (.inr rfl)
  | new => exact .new (by simp only [sockets.UdpEntry.EMPTY, sockets.udp.Pending.NONE]) .empty

/-- The entry of a free row was written, after that row was left or made. -/
private theorem UdpEntryAdded.named {before mid} (freed : UdpEntryFreed before (some mid)) (free : mid.state = .Free)
    {next : sockets.UdpEntry} (none_ : next.pending.len = core.num.Usize.MAX)
    (words : OptionsCounted next.ip_options) : UdpEntryAdded before (some next) := by
  cases freed with
  | same => exact .written (by simp [free]) (.inl none_) (.inl words)
  | left leaving => exact .written (by simp [leaving]) (.inl none_) (.inl words)
  | new => exact .new none_ words

/-- What they do to the entries and the rows. -/
structure UdpTableAdded (udp : sockets.UdpMemory UM UE U P Rows Addr) (before after : UdpSocks) : Prop where
  layer : after.udp = { before.udp with rows := after.udp.rows }
  entries : ∀ old, (entriesOf udp).as_ref before.entries = ok old →
    ∃ new, (entriesOf udp).as_ref after.entries = ok new ∧ ∀ i : Nat, UdpEntryAdded old.val[i]? new.val[i]?
  some_ : ∀ i row, (rowsOf udp).row before.udp.rows i = ok (some row) →
    ∃ next, (rowsOf udp).row after.udp.rows i = ok (some next) ∧ UdpRowReused udp row next
  none_ : ∀ i, (rowsOf udp).row before.udp.rows i = ok none → (rowsOf udp).row after.udp.rows i = ok none ∨
    udp.AT_OPEN = ok true ∧ ∃ next, (rowsOf udp).row after.udp.rows i = ok (some next) ∧ UdpRowBare udp next
  /-- The row of a socket is not touched. -/
  named : ∀ old, (entriesOf udp).as_ref before.entries = ok old → ∀ (i : Usize) e, old[i]? = some e →
    e.state = .Named → (rowsOf udp).row after.udp.rows i = (rowsOf udp).row before.udp.rows i

theorem _root_.StackEffect.UdpTableReused.added {before after : UdpSocks} (reused : UdpTableReused udp before after) :
    UdpTableAdded udp before after where
  layer := reused.layer
  entries old read := (reused.entries old read).imp fun _ new => ⟨new.1, fun i => (new.2 i).added⟩
  some_ := reused.some_
  none_ := reused.none_
  named := reused.named

/-- What the whole of `add` does. -/
theorem UdpTableAdd.added {before after : UdpSocks} {buffers : sockets.layout.UdpBuffers}
    {answer : core.result.Result sockets.UdpHandle sockets.Full} (add : UdpTableAdd udp before buffers answer after) :
    UdpTableAdded udp before after := by
  cases add with
  | misfit => exact (UdpTableReused.refl _).added
  | full _ _ _ _ _ _ reused => exact reused.added
  | @named _ _ at_ mid entries _ _ _ _ _ _ free reused read named =>
    cases named with
    | named _ _ _ _ _ left =>
      refine { reused.added with entries := fun old readOld => ⟨_, left, fun i => ?_⟩ }
      obtain ⟨_, again, freed⟩ := reused.entries old readOld
      cases Library.ok_inj (read.symm.trans again)
      obtain ⟨_, e, again, was, state, -⟩ := free.entry
      cases Library.ok_inj (read.symm.trans again)
      have was : entries.val[at_.val]? = some e := was
      rw [Slice.set_opt_val_eq, list_set_opt_some]
      by_cases here : at_.val = i
      · subst here
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp was).1]
        exact .named (was ▸ freed at_.val) state
          (by simp only [newUdpEntry, sockets.UdpEntry.EMPTY, sockets.udp.Pending.NONE]) .empty
      · rw [List.getElem?_set_ne here]
        exact (freed i).added

/-- Of a row that is bound only the deferral mark is written. -/
theorem _root_.StackEffect.UdpRowReused.waiting {row next : Socket U P} (reused : UdpRowReused udp row next)
    (bound : row.port ≠ 0#u16) : ∃ waiting, next = { row with waiting } := by
  cases reused with
  | same | settled => exact ⟨_, rfl⟩
  | refit _ _ refit => exact absurd refit.port bound

/-- A room stays, octets, place and all. -/
theorem UdpTableAdded.live {before after : UdpSocks} (added : UdpTableAdded udp before after)
    {handle : sockets.UdpHandle} {slot : Usize} {row : Socket U P} {pending : sockets.udp.Pending} {written : Slice U8}
    {capacity : Usize} (table : UdpSocketOccupiedTable udp before capacity) (minted : handle.tag ≠ 0#u64)
    (live : UdpRoomLive udp before handle slot row pending written) :
    ∃ next, UdpRowAged (memOf udp) row next ∧ UdpRoomLive udp after handle slot next pending written := by
  obtain ⟨entry, selected, isPending⟩ := live.stands.entry
  have named := selected.named table minted
  obtain ⟨old, read, here⟩ := selected.read
  obtain ⟨new, readNew, each⟩ := added.entries old read
  have there : new.val[slot.val]? = some entry := by
    have one := each slot.val
    rw [here] at one
    generalize new.val[slot.val]? = now at one
    cases one with
    | same => rfl
    | written unnamed => exact absurd named unnamed
  have lookup := selected.selected
  rw [udpRow_of_eq read, ← selected.row, here] at lookup
  have selected' : UdpSplitEntryAt udp after handle slot entry :=
    ⟨by rw [udpRow_of_eq readNew, ← selected.row, there]; exact lookup, selected.row, ⟨new, readNew, there⟩,
      selected.tag⟩
  obtain ⟨_, readRow, one⟩ := added.some_ slot row live.stands.read
  obtain ⟨waiting, rfl⟩ := one.waiting live.bound
  exact ⟨{ row with waiting := waiting }, ⟨rfl, rfl, rfl, .refl _⟩, ⟨⟨entry, selected', isPending⟩, live.stands.active, live.stands.length,
    readRow, live.stands.bytes⟩, live.bound, live.home⟩

end StackGlue.Poll
