import CoreProofs.Lemmas.Loop.For
import FictionetStack.Groups.sockets_layout_TcpBuffers_sizes
import FictionetStack.Groups.sockets_tcp_TcpSockets_first_free_loop
import FictionetStack.Groups.sockets_tcp_TcpSockets_free_row_loop
import StackProofs.Effect.Sockets.TcpRows
import StackProofs.Lemmas.SmallestFirst
import StackProofs.Top.Glue.PollPublicSocketObservationsTcpLiveState
import TcpLayer.Top.Calls.Sizes

/-! # `TcpSockets.first_free` and `TcpSockets.free_row`, the one place proofs read them

The walks over the table for a row that a new socket can have: the first that is free, and the smallest that is free and
large enough. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage
open fictionet_layer_tcp.memory (BufferSizes)

set_option autoImplicit false

namespace StackEffect

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {table : sockets.tcp.TcpSockets TM TE B G C O} {at_ : Usize} {least : BufferSizes}

/-- `free` says yes of a row whose entry is free and can be used once more. -/
theorem tcpSockets_free_iff {entries : Slice sockets.TcpEntry}
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref table.entries = ok entries) :
    ∃ yes, sockets.tcp.TcpSockets.free tcp table at_ = ok yes ∧
      (yes = true ↔ ∃ e, entries[at_]? = some e ∧ e.state = .Free ∧ e.generation < core.num.U32.MAX) := by
  unfold sockets.tcp.TcpSockets.free
  simp only [read, core.slice.Slice.get, Std.bind_ok]
  cases entries[at_]? with
  | none => exact ⟨false, rfl, by simp⟩
  | some e => cases state : e.state <;> simp [state]

/-! ## The first free row -/

/-- The first free row, or that there is none. -/
def FirstFree (tcp : sockets.TcpMemory TM TE B G C O) (table : sockets.tcp.TcpSockets TM TE B G C O) (rows : Usize) :
    Option Usize → Prop
  | some at_ => at_.val < rows.val ∧ sockets.tcp.TcpSockets.free tcp table at_ = ok true ∧
      ∀ i : Usize, i.val < at_.val → sockets.tcp.TcpSockets.free tcp table i = ok false
  | none => ∀ i : Usize, i.val < rows.val → sockets.tcp.TcpSockets.free tcp table i = ok false

theorem tcpSockets_first_free_spec {rows : Usize} (counted : sockets.tcp.TcpSockets.rows tcp table = ok rows)
    {entries : Slice sockets.TcpEntry}
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref table.entries = ok entries) :
    ∃ found, sockets.tcp.TcpSockets.first_free tcp table = ok found ∧ FirstFree tcp table rows found := by
  have walk (at_ : Usize) (used : ∀ i : Usize, i.val < at_.val → sockets.tcp.TcpSockets.free tcp table i = ok false) :
      ∃ found, sockets.tcp.TcpSockets.first_free_loop tcp table rows at_ = ok found ∧ FirstFree tcp table rows found := by
    generalize distance : rows.val - at_.val = left
    induction left using Nat.strong_induction_on generalizing at_ with
    | _ left ih =>
    subst left
    rw [sockets.tcp.TcpSockets.first_free_loop.eq_def]
    split
    · next inside =>
      have inside : at_.val < rows.val := inside
      obtain ⟨yes, free, -⟩ := tcpSockets_free_iff (table := table) (at_ := at_) read
      rw [free, Std.bind_ok]
      cases yes with
      | true => exact ⟨_, rfl, inside, free, used⟩
      | false =>
        obtain ⟨next, added, one⟩ := Loop.loopIndex_next at_ rows inside
        simp only [Bool.false_eq_true, ↓reduceIte, added, Std.bind_ok]
        refine ih _ (by omega) next (fun i before => ?_) rfl
        obtain earlier | same : i.val < at_.val ∨ i.val = at_.val := by omega
        · exact used i earlier
        · exact UScalar.eq_of_val_eq same ▸ free
    · next past =>
      have past : ¬ at_.val < rows.val := past
      exact ⟨_, rfl, fun i inside => used i (by omega)⟩
  unfold sockets.tcp.TcpSockets.first_free
  rw [counted, Std.bind_ok]
  exact walk 0#usize fun i before => absurd before (Nat.not_lt_zero _)

/-! ## The smallest row that is large enough -/

/-- What a row for a socket with `buffers` has at least. A program that named no number of runs asks for none. -/
def leastFor (buffers : sockets.layout.TcpBuffers) : BufferSizes :=
  ⟨buffers.receive_bytes, buffers.send_bytes, buffers.early_runs.getD 0#usize⟩

theorem tcpBuffers_sizes (buffers : sockets.layout.TcpBuffers) :
    sockets.layout.TcpBuffers.sizes buffers = ok (leastFor buffers) := by
  unfold sockets.layout.TcpBuffers.sizes leastFor
  cases buffers.early_runs <;> rfl

/-- No size of `a` is larger than that of `b`. -/
structure SizesLe (a b : BufferSizes) : Prop where
  receive : a.receive_bytes.val ≤ b.receive_bytes.val
  send : a.send_bytes.val ≤ b.send_bytes.val
  early : a.early_runs.val ≤ b.early_runs.val

/-- The octets of both buffers, as the code adds them. -/
def _root_.fictionet_layer_tcp.memory.BufferSizes.octets (sizes : BufferSizes) : Nat :=
  min Usize.max (sizes.receive_bytes.val + sizes.send_bytes.val)

/-- Sizes are compared by their octets, and then by their runs. -/
def sizesRank (sizes : BufferSizes) : ℕ ×ₗ ℕ := toLex (sizes.octets, sizes.early_runs.val)

theorem SizesLe.rank {a b : BufferSizes} (le : SizesLe a b) : sizesRank a ≤ sizesRank b := by
  have := le.receive
  have := le.send
  refine Prod.Lex.toLex_mono ⟨?_, le.early⟩
  simp only [BufferSizes.octets]
  omega

/-- Larger than the sizes of any row: the walk starts with them. -/
def most : BufferSizes := ⟨core.num.Usize.MAX, core.num.Usize.MAX, core.num.Usize.MAX⟩

private theorem most_octets : most.octets = Usize.max := by
  have : core.num.Usize.MAX.val = Usize.max := by scalar_tac
  simp only [BufferSizes.octets, most]
  omega

private theorem smaller_returns (a b : BufferSizes) :
    ∃ yes, sockets.tcp.smaller a b = ok yes ∧ (yes = true ↔ sizesRank a < sizesRank b) := by
  have octets (sizes : BufferSizes) :
      (core.num.Usize.saturating_add sizes.receive_bytes sizes.send_bytes).val = sizes.octets := by
    rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq, BufferSizes.octets]
  simp only [sockets.tcp.smaller, sockets.tcp.octets, Std.bind_ok]
  refine ⟨_, rfl, ?_⟩
  simp only [sizesRank, Prod.Lex.toLex_lt_toLex, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, UScalar.lt_equiv,
    UScalar.eq_equiv, octets]

/-- A new socket can have the row at `at_`: the row is free, and its memory has the sizes `held`, which are at least `least`.
The walk takes only a row that is smaller than the largest sizes there are, with which it starts. -/
structure TcpRowSuits (tcp : sockets.TcpMemory TM TE B G C O) (table : sockets.tcp.TcpSockets TM TE B G C O)
    (least : BufferSizes) (at_ : Usize) (held : BufferSizes) : Prop where
  inside : ∃ rows, sockets.tcp.TcpSockets.rows tcp table = ok rows ∧ at_.val < rows.val
  free : sockets.tcp.TcpSockets.free tcp table at_ = ok true
  has : sockets.tcp.TcpSockets.buffer_sizes tcp table at_ = ok held
  enough : SizesLe least held
  small : sizesRank held < sizesRank most

/-- Buffers that together do not fill the address space are smaller than that. -/
theorem sizesRank_lt_most {held : BufferSizes} (small : held.receive_bytes.val + held.send_bytes.val < Usize.max) :
    sizesRank held < sizesRank most := by
  refine Prod.Lex.toLex_lt_toLex.mpr (.inl ?_)
  rw [most_octets]
  exact (min_le_right _ _).trans_lt small

/-- The sizes of a place are there, with a row or without. -/
theorem tcpSockets_buffer_sizes_returns (laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (at_ : Usize) : ∃ held, sockets.tcp.TcpSockets.buffer_sizes tcp table at_ = ok held := by
  obtain ⟨row, _, read, -⟩ := laws.rows.1 table.host.rows at_
  cases row with
  | none =>
    simp only [sockets.tcp.TcpSockets.buffer_sizes, TcpTop.buffer_sizes_none read, Std.bind_ok]
    exact ⟨_, rfl⟩
  | some row => exact ⟨_, StackGlue.Poll.tcpSockets_buffer_sizes laws read⟩

/-- `free_row` answers the smallest of the rows that suit, and `none` only where no row does. -/
theorem tcpSockets_free_row_spec (laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    {rows : Usize} (counted : sockets.tcp.TcpSockets.rows tcp table = ok rows) {entries : Slice sockets.TcpEntry}
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref table.entries = ok entries) (least : BufferSizes) :
    ∃ found, sockets.tcp.TcpSockets.free_row tcp table least = ok found ∧
      SmallestFirst (TcpRowSuits tcp table least) sizesRank found := by
  have walk (at_ : Usize) (found : Option Usize) (fewest : BufferSizes)
      (walked : Walked (TcpRowSuits tcp table least) sizesRank at_ found fewest)
      (small : sizesRank fewest ≤ sizesRank most) :
      ∃ out, sockets.tcp.TcpSockets.free_row_loop tcp table least rows found fewest.receive_bytes fewest.send_bytes
        fewest.early_runs at_ = ok out ∧ SmallestFirst (TcpRowSuits tcp table least) sizesRank out := by
    generalize distance : rows.val - at_.val = left
    induction left using Nat.strong_induction_on generalizing at_ found fewest with
    | _ left ih =>
    subst left
    obtain ⟨more, goesOn, whether⟩ := smaller_returns least fewest
    rw [sockets.tcp.TcpSockets.free_row_loop.eq_def]
    split
    · next inside =>
      have inside : at_.val < rows.val := inside
      obtain ⟨next, added, one⟩ := Loop.loopIndex_next at_ rows inside
      obtain ⟨held, sizes⟩ := tcpSockets_buffer_sizes_returns (table := table) laws at_
      obtain ⟨yes, free, -⟩ := tcpSockets_free_iff (table := table) (at_ := at_) read
      obtain ⟨fewer, compared, less⟩ := smaller_returns held fewest
      have goes := ih (rows.val - next.val) (by omega) next (distance := rfl)
      -- A row that suits has the sizes read.
      have its {size} (suits : TcpRowSuits tcp table least at_ size) : size = held :=
        Library.ok_inj (suits.has.symm.trans sizes)
      simp only [goesOn, sizes, free, compared, added, Std.bind_ok]
      cases more with
      | false =>
        have enough : sizesRank fewest ≤ sizesRank least := not_lt.mp (mt whether.mpr nofun)
        exact ⟨_, rfl, walked.stop fun i size _ suits => enough.trans suits.enough.rank⟩
      | true =>
        by_cases suits : TcpRowSuits tcp table least at_ held ∧ fewer = true
        · obtain ⟨here, rfl⟩ := suits
          cases Library.ok_inj (free.symm.trans here.free)
          obtain ⟨receive, send, early⟩ := here.enough
          simp only [ge_iff_le, UScalar.le_equiv, receive, send, early, Std.bind_ok, ↓reduceIte, uncurry_apply_pair]
          exact goes _ held (walked.take one here (fun _ => its) (less.mp rfl)) ((less.mp rfl).le.trans small)
        · have pass := goes found fewest (walked.pass one fun size here => by
            cases its here
            exact not_lt.mp fun smaller => suits ⟨here, less.mpr smaller⟩) small
          cases yes with
          | false => simpa only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, uncurry_apply_pair] using pass
          | true =>
            simp only [↓reduceIte]
            split_ifs with receive send early taken
            · exact (suits ⟨⟨⟨_, counted, inside⟩, free, sizes, ⟨receive, send, early⟩,
                (less.mp taken).trans_le small⟩, taken⟩).elim
            all_goals simpa only [Std.bind_ok, uncurry_apply_pair] using pass
    · next past =>
      have past : ¬ at_.val < rows.val := past
      exact ⟨_, rfl, walked.stop fun i size later suits => by
        obtain ⟨_, again, inside⟩ := suits.inside
        cases Library.ok_inj (counted.symm.trans again)
        omega⟩
  unfold sockets.tcp.TcpSockets.free_row
  rw [counted, Std.bind_ok]
  exact walk 0#usize none most (.start fun _ _ suits => suits.small) le_rfl

/-- A table with the same rows and entries has the same row to give. -/
theorem tcpSockets_free_row_congr {other : sockets.tcp.TcpSockets TM TE B G C O}
    (rows : other.host.rows = table.host.rows) (entries : other.entries = table.entries) (least : BufferSizes) :
    sockets.tcp.TcpSockets.free_row tcp other least = sockets.tcp.TcpSockets.free_row tcp table least := by
  have sizes (i) : sockets.tcp.TcpSockets.buffer_sizes tcp other i = sockets.tcp.TcpSockets.buffer_sizes tcp table i := by
    simp only [sockets.tcp.TcpSockets.buffer_sizes, TcpTop.buffer_sizes_of_rows rows]
  have free (i) : sockets.tcp.TcpSockets.free tcp other i = sockets.tcp.TcpSockets.free tcp table i := by
    simp only [sockets.tcp.TcpSockets.free, entries]
  have walk (least : BufferSizes) (count : Usize) (found : Option Usize) (receive send early at_ : Usize) :
      sockets.tcp.TcpSockets.free_row_loop tcp other least count found receive send early at_ =
        sockets.tcp.TcpSockets.free_row_loop tcp table least count found receive send early at_ := by
    generalize distance : count.val - at_.val = left
    induction left using Nat.strong_induction_on generalizing least at_ found receive send early with
    | _ left ih =>
    subst left
    rw [sockets.tcp.TcpSockets.free_row_loop.eq_def, sockets.tcp.TcpSockets.free_row_loop.eq_def tcp table]
    split
    · next inside =>
      have inside : at_.val < count.val := inside
      obtain ⟨next, added, one⟩ := Loop.loopIndex_next at_ count inside
      simp only [sizes, free, added, Std.bind_ok,
        fun least found receive send early => ih _ (by omega) least found receive send early next rfl]
    · rfl
  simp only [sockets.tcp.TcpSockets.free_row, tcpSockets_rows_eq, rows, walk]

/-- The first free row is the one picked where it has just the sizes asked for. -/
theorem tcpSockets_free_row_first (laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    {rows : Usize} (counted : sockets.tcp.TcpSockets.rows tcp table = ok rows) {entries : Slice sockets.TcpEntry}
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref table.entries = ok entries)
    (suits : TcpRowSuits tcp table least at_ least)
    (used : ∀ i : Usize, i.val < at_.val → sockets.tcp.TcpSockets.free tcp table i = ok false) :
    sockets.tcp.TcpSockets.free_row tcp table least = ok (some at_) := by
  obtain ⟨found, looked, picked⟩ := tcpSockets_free_row_spec laws counted read least
  cases found with
  | none => exact absurd suits (picked _ _)
  | some j =>
    obtain ⟨size, chosen, best⟩ := picked
    have early : ¬ j.val < at_.val := fun before => nomatch Library.ok_inj (chosen.free.symm.trans (used j before))
    have late : ¬ at_.val < j.val := fun after => ((best _ _ suits).2 after).not_ge chosen.enough.rank
    rw [looked, UScalar.eq_of_val_eq (show j.val = at_.val by omega)]

end StackEffect
