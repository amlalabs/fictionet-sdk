import StackProofs.Effect.Sockets.UdpQueuesLeft
import StackProofs.Top.Glue.PollPublicUdpLifecycleCloseOutcome
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeFrame
import StackProofs.Top.Glue.PollPublicUdpTableAdd

/-! # Where a row takes its queues at an open, a free row has none

A sweep, an open, a close and a write to a named entry keep it so. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect UdpLayerTop
open StackEffect.StorageSliceVec (UdpMemoryLaws UdpStorageLaws)
open fictionet_layer_udp.memory (QueueSizes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "entriesOf" udp => sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp
variable {before after : sockets.udp.UdpSockets UM UE U P Rows Addr} {capacity : Usize}

/-- Where rows take their queues at an open, a free row has none, but for the row `but`. -/
def UdpFreeBareBut (udp : sockets.UdpMemory UM UE U P Rows Addr) (but : Option Usize) (table : UdpSocks) : Prop :=
  udp.AT_OPEN = ok true → ∀ entries, (entriesOf udp).as_ref table.entries = ok entries → ∀ i e row, but ≠ some i →
    entries[i]? = some e → e.state = .Free → (udpRowsOf udp).row table.udp.rows i = ok (some row) →
      UdpRowHolds udp row .NONE

abbrev UdpFreeBare (udp : sockets.UdpMemory UM UE U P Rows Addr) (table : UdpSocks) : Prop :=
  UdpFreeBareBut udp none table

/-- The entry at `at_` was written, and no row but its own. -/
private theorem UdpFreeBareBut.written {but : Option Usize} (bare : UdpFreeBareBut udp but before) {at_ : Usize}
    (mine : ∀ i, but = some i → i = at_) {old : Slice sockets.UdpEntry} {next : sockets.UdpEntry}
    (read : (entriesOf udp).as_ref before.entries = ok old)
    (left : (entriesOf udp).as_ref after.entries = ok (old.set_opt at_ (some next))) (inside : at_.val < old.val.length)
    (rows : ∀ i, i ≠ at_ → (udpRowsOf udp).row after.udp.rows i = (udpRowsOf udp).row before.udp.rows i)
    (here : udp.AT_OPEN = ok true → next.state = .Free → ∀ row,
      (udpRowsOf udp).row after.udp.rows at_ = ok (some row) → UdpRowHolds udp row .NONE) : UdpFreeBare udp after := by
  intro gives new readNew i e row _ found free now
  cases Library.ok_inj (left.symm.trans readNew)
  by_cases is : i = at_
  · subst is
    rw [slice_set_opt_some_getElem?_self _ _ _ inside] at found
    cases found
    exact here gives free row now
  · rw [slice_set_opt_some_getElem?_ne _ _ _ _ (Ne.symm is)] at found
    exact bare gives old read i e row (fun but => is (mine i but)) found free ((rows i is).symm.trans now)

/-- A named entry is not free. -/
theorem UdpSlotWritten.bare {slot : Usize} {entry next : sockets.UdpEntry}
    (wrote : UdpSlotWritten udp slot entry next before after) (named : next.state = .Named)
    (bare : UdpFreeBare udp before) : UdpFreeBare udp after := by
  obtain ⟨old, new, read, readNew, was, is⟩ := wrote.entries
  refine bare.written nofun read (at_ := slot) (next := next) ?_ (List.getElem?_eq_some_iff.mp was).1 wrote.rows
    fun _ free => nomatch named.symm.trans free
  rw [readNew]
  congr 1
  apply Slice.ext
  rw [is, Slice.set_opt_val_eq, list_set_opt_some]

/-- A closed socket leaves a row without queues, or waits there. -/
theorem UdpCloseOutcome.bare {h : sockets.UdpHandle} {slot : Usize} {entries : Slice sockets.UdpEntry}
    {entry : sockets.UdpEntry} {row : Option (Socket U P)} (closed : UdpCloseOutcome udp before after h slot entries entry row)
    (bare : UdpFreeBare udp before) : UdpFreeBare udp after := by
  refine bare.written nofun closed.priorEntries closed.entriesAfter (List.getElem?_eq_some_iff.mp closed.selected).1
    closed.others fun gives free next now => ?_
  cases row with
  | none => cases Library.ok_inj ((closed.none_ rfl).symm.trans now)
  | some old =>
    rcases closed.queues old next rfl now with ⟨_, waits⟩ | ⟨_, none_⟩
    · simp [udpRemovedEntry, waits gives] at free
    · exact none_.holds

/-- One more row has none. -/
private theorem UdpTableGrown.bare {more : Bool} (grown : UdpTableGrown udp before after more)
    (table : UdpSocketOccupiedTable udp before capacity) (bare : UdpFreeBare udp before) : UdpFreeBare udp after := by
  obtain ⟨_, _, rows, fresh⟩ := grown.storage.rows
  obtain ⟨_, _, _, reads⟩ := rows capacity table.rowCount
  obtain ⟨old, read, size, -⟩ := table.backing
  obtain ⟨new, readNew, is⟩ := grown.storage.entries old read
  intro gives entries again i e row _ found free now
  cases Library.ok_inj (readNew.symm.trans again)
  rw [reads] at now
  split at now
  · next below =>
    rw [slice_getElem?_eq_val, is, List.getElem?_append_left (size ▸ below : i.val < old.length), ← slice_getElem?_eq_val] at found
    exact bare gives old read i e row nofun found free now
  · obtain ⟨_, _, fits⟩ := (fresh row (List.mem_of_getElem? (Library.ok_inj now))).queues
    exact UdpHasQueues.holds (.of_fits (by simpa [QueueSizes.NONE] using fits))

variable (layer : UdpStorageLaws (udpMemOf udp)) (memory : UdpMemoryLaws udp)
include layer memory

/-- The row found for a new socket has its queues, and every other free one has none. -/
private theorem _root_.StackEffect.UdpRowFound.bare {sizes : QueueSizes} {found : Option Usize}
    (table : UdpSocketOccupiedTable udp before capacity) (size : SizesFit sizes)
    (ran : UdpRowFound udp before sizes found after) (bare : UdpFreeBare udp before) : UdpFreeBareBut udp found after := by
  have fitted {table : UdpSocks} (bare : UdpFreeBare udp table) {at_ did host}
      (fitted : UdpRowFitted udp table.udp at_ sizes did host) :
      UdpFreeBareBut udp (if did then some at_ else none) { table with udp := host } := by
    have refit := (fitted.refit layer.rows memory size).1
    refine fun gives entries read i e row other found free now => bare gives entries read i e row nofun found free ?_
    by_cases is : i = at_
    · subst is
      cases did with
      | false => exact refit.here.symm.trans now
      | true => exact absurd rfl other
    · exact (refit.others i is).symm.trans now
  cases ran with
  | kept keeps => exact fun gives => nomatch Library.ok_inj (keeps.symm.trans gives)
  | free _ _ fits => exact fitted bare fits
  | full _ _ grew =>
    obtain ⟨_, _, again, grown⟩ := udpSockets_grow_exact layer.rows memory table.rowCount
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (again.symm.trans grew)
    exact grown.bare table bare
  | made _ _ _ grew fits =>
    obtain ⟨_, _, again, grown⟩ := udpSockets_grow_exact layer.rows memory table.rowCount
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (again.symm.trans grew)
    exact fitted (grown.bare table bare) fits

variable (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
    udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
include entriesLaw

/-- The rows that closed sockets leave have none. -/
theorem udpSockets_sweep_leaving_bare (table : UdpSocketOccupiedTable udp before capacity)
    (ran : sockets.udp.UdpSockets.sweep_leaving udp before = ok after) (bare : UdpFreeBare udp before) :
    UdpFreeBare udp after := by
  obtain ⟨_, again, steps, -⟩ := udpSockets_sweep_leaving_spec layer entriesLaw memory (before := before) table.rowCount
  cases Library.ok_inj (ran.symm.trans again)
  clear ran again
  suffices UdpSocketOccupiedTable udp after capacity ∧ UdpFreeBare udp after from this.2
  induction steps with
  | refl => exact ⟨table, bare⟩
  | tail _ step ih =>
    obtain ⟨table, bare⟩ := ih
    obtain ⟨at_, step⟩ := step
    obtain ⟨entries, _, read, again, settled⟩ := udpSockets_free_if_settled_spec layer entriesLaw memory _ at_
    cases Library.ok_inj (step.symm.trans again)
    refine ⟨settled.occupied layer.rows table read, ?_⟩
    cases settled with
    | kept => exact bare
    | freed was leaving idle settled left =>
      refine bare.written nofun read left (List.getElem?_eq_some_iff.mp was).1 (fun _ => settled.others)
        fun gives _ row now => ?_
      obtain ⟨old, readOld, -⟩ := (settled.reused idle).back layer.rows now
      exact settled.bare gives readOld (table.unbound _ read at_ _ was (by simp [leaving]) old readOld) (idle old readOld) now |>.holds

theorem _root_.StackEffect.UdpSwept.bare (swept : UdpSwept udp before after)
    (table : UdpSocketOccupiedTable udp before capacity) : UdpFreeBare udp before → UdpFreeBare udp after :=
  udpSockets_sweep_leaving_bare layer memory entriesLaw table (swept.table layer entriesLaw memory table).1

/-- `add` gives queues to no row but that of the new socket. -/
theorem UdpTableAdd.bare {buffers : sockets.layout.UdpBuffers} {answer : core.result.Result sockets.UdpHandle sockets.Full}
    (table : UdpSocketOccupiedTable udp before capacity) (add : UdpTableAdd udp before buffers answer after)
    (bare : UdpFreeBare udp before) : UdpFreeBare udp after := by
  have found {swept sizes found after} (sweep : sockets.udp.UdpSockets.sweep_leaving udp before = ok swept)
      (size : SizesFit sizes) (ran : UdpRowFound udp swept sizes found after) : UdpFreeBareBut udp found after := by
    obtain ⟨_, again, _, _, occupied, -⟩ := udpSockets_sweep_leaving_table layer entriesLaw memory table
    cases Library.ok_inj (sweep.symm.trans again)
    exact ran.bare layer memory occupied size (udpSockets_sweep_leaving_bare layer memory entriesLaw table sweep bare)
  cases add with
  | misfit => exact bare
  | full _ fit sweep _ ran => exact found sweep fit.2 ran
  | named _ fit sweep ran _ _ read named =>
    cases named with
    | named _ _ _ was _ left =>
      exact (found sweep fit.2 ran).written (fun _ is => (Option.some.inj is).symm) read left
        (List.getElem?_eq_some_iff.mp was).1 (fun _ _ => rfl) fun _ free => by simp [newUdpEntry] at free

end StackGlue.Poll
