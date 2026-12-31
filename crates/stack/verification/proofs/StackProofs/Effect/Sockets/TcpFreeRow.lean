import CoreProofs.Lemmas.Loop.For
import FictionetStack.Groups.sockets_tcp_TcpSockets_free_row_loop
import StackProofs.Effect.Sockets.TcpRows
import StackProofs.Top.Glue.PollPublicSocketObservationsTcpLiveState
import TcpLayer.Top.Calls.Sizes

/-! # `TcpSockets.free_row`, the one place proofs read it

The walk over the table for a row that a new socket can have. -/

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

/-- The octets of both buffers. -/
def _root_.fictionet_layer_tcp.memory.BufferSizes.octets (sizes : BufferSizes) : Nat :=
  sizes.receive_bytes.val + sizes.send_bytes.val

/-- A new socket can have the row at `at_`: the row is free, and its buffers have the sizes `least`. The walk takes no row
whose buffers together would fill the address space. -/
structure TcpRowSuits (tcp : sockets.TcpMemory TM TE B G C O) (table : sockets.tcp.TcpSockets TM TE B G C O)
    (least : BufferSizes) (at_ : Usize) : Prop where
  inside : ∃ rows, sockets.tcp.TcpSockets.rows tcp table = ok rows ∧ at_.val < rows.val
  free : sockets.tcp.TcpSockets.free tcp table at_ = ok true
  holds : ∃ held, sockets.tcp.TcpSockets.buffer_sizes tcp table at_ = ok held ∧
    least.receive_bytes.val ≤ held.receive_bytes.val ∧ least.send_bytes.val ≤ held.send_bytes.val ∧
    held.receive_bytes.val + held.send_bytes.val < Usize.max

private theorem saturating_add_val (a b : Usize) :
    (core.num.Usize.saturating_add a b).val = min Usize.max (a.val + b.val) := by
  rw [core.num.Usize.saturating_add_val_eq, show UScalar.max UScalarTy.Usize = Usize.max by scalar_tac]

/-- The sizes of a place are there, with a row or without. -/
theorem tcpSockets_buffer_sizes_returns (laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (at_ : Usize) : ∃ held, sockets.tcp.TcpSockets.buffer_sizes tcp table at_ = ok held := by
  obtain ⟨row, _, read, -⟩ := laws.rows.1 table.host.rows at_
  cases row with
  | none =>
    simp only [sockets.tcp.TcpSockets.buffer_sizes, TcpTop.buffer_sizes_none read, Std.bind_ok]
    exact ⟨_, rfl⟩
  | some row => exact ⟨_, StackGlue.Poll.tcpSockets_buffer_sizes laws read⟩

/-- The row of those that suit whose buffers have the fewest octets together, and of several the first. -/
structure TcpRowPicked (tcp : sockets.TcpMemory TM TE B G C O) (table : sockets.tcp.TcpSockets TM TE B G C O)
    (least : BufferSizes) (at_ : Usize) : Prop extends TcpRowSuits tcp table least at_ where
  first : ∀ {other held has}, TcpRowSuits tcp table least other →
    sockets.tcp.TcpSockets.buffer_sizes tcp table at_ = ok held → sockets.tcp.TcpSockets.buffer_sizes tcp table other = ok has →
      held.octets < has.octets ∨ held.octets = has.octets ∧ at_.val ≤ other.val

/-- What the walk answers: the row picked, or that none suits. -/
abbrev FreeRowAnswer (tcp : sockets.TcpMemory TM TE B G C O) (table : sockets.tcp.TcpSockets TM TE B G C O)
    (least : BufferSizes) : Option Usize → Prop
  | some at_ => TcpRowPicked tcp table least at_
  | none => ∀ at_, ¬ TcpRowSuits tcp table least at_

/-- The walk came to `at_`. Of the rows before it that suit, `found` has the fewest octets, and they are `fewest`. -/
private structure Walked (tcp : sockets.TcpMemory TM TE B G C O) (table : sockets.tcp.TcpSockets TM TE B G C O)
    (least : BufferSizes) (at_ : Usize) (found : Option Usize) (fewest : Usize) : Prop where
  none_ : found = none → fewest.val = Usize.max
  some_ : ∀ {b}, found = some b → TcpRowSuits tcp table least b ∧ b.val < at_.val ∧
    ∃ held, sockets.tcp.TcpSockets.buffer_sizes tcp table b = ok held ∧ fewest.val = held.octets
  passed : ∀ {i : Usize} {has}, i.val < at_.val → TcpRowSuits tcp table least i →
    sockets.tcp.TcpSockets.buffer_sizes tcp table i = ok has →
      ∃ b, found = some b ∧ (fewest.val < has.octets ∨ fewest.val = has.octets ∧ b.val ≤ i.val)

namespace Walked

variable {next found : Option Usize} {fewest one : Usize} {held : BufferSizes} (walked : Walked tcp table least at_ found fewest)
  (one_ : one.val = at_.val + 1) (sizes : sockets.tcp.TcpSockets.buffer_sizes tcp table at_ = ok held)
include walked one_ sizes

/-- The row at `at_` is no better than the one found. -/
private theorem pass (worse : TcpRowSuits tcp table least at_ → fewest.val ≤ held.octets) :
    Walked tcp table least one found fewest where
  none_ := walked.none_
  some_ is := have ⟨suits, before, held⟩ := walked.some_ is; ⟨suits, by omega, held⟩
  passed {i has} before suits read := by
    obtain earlier | same : i.val < at_.val ∨ i.val = at_.val := by omega
    · exact walked.passed earlier suits read
    obtain rfl := UScalar.eq_of_val_eq same
    cases Library.ok_inj (sizes.symm.trans read)
    have least_ := worse suits
    cases found with
    | none =>
      obtain ⟨_, again, -, -, small⟩ := suits.holds
      cases Library.ok_inj (sizes.symm.trans again)
      have := walked.none_ rfl
      exact absurd small (by simp only [BufferSizes.octets] at least_; omega)
    | some b => exact ⟨b, rfl, least_.lt_or_eq.imp_right fun is => ⟨is, (walked.some_ rfl).2.1.le⟩⟩

/-- It suits, and has fewer octets. -/
private theorem take {fewer : Usize} (suits : TcpRowSuits tcp table least at_) (is : fewer.val = held.octets)
    (less : fewer.val < fewest.val) : Walked tcp table least one (some at_) fewer where
  none_ := nofun
  some_ is' := by cases is'; exact ⟨suits, by omega, held, sizes, is⟩
  passed {i has} before suits read := by
    refine ⟨_, rfl, ?_⟩
    obtain earlier | same : i.val < at_.val ∨ i.val = at_.val := by omega
    · obtain ⟨_, -, least_⟩ := walked.passed earlier suits read
      omega
    obtain rfl := UScalar.eq_of_val_eq same
    cases Library.ok_inj (sizes.symm.trans read)
    exact .inr ⟨is, le_rfl⟩

end Walked

/-- `free_row` answers the row picked of those that suit, and `none` only where no row does. -/
theorem tcpSockets_free_row_spec (laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    {rows : Usize} (counted : sockets.tcp.TcpSockets.rows tcp table = ok rows) {entries : Slice sockets.TcpEntry}
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref table.entries = ok entries) (least : BufferSizes) :
    ∃ found, sockets.tcp.TcpSockets.free_row tcp table least = ok found ∧ FreeRowAnswer tcp table least found := by
  have walk (at_ : Usize) (found : Option Usize) (fewest : Usize) (walked : Walked tcp table least at_ found fewest) :
      ∃ out, sockets.tcp.TcpSockets.free_row_loop tcp table least.receive_bytes least.send_bytes
        (core.num.Usize.saturating_add least.receive_bytes least.send_bytes) rows found fewest at_ = ok out ∧
          FreeRowAnswer tcp table least out := by
    generalize distance : rows.val - at_.val = left
    induction left using Nat.strong_induction_on generalizing at_ found fewest with
    | _ left ih =>
    subst left
    rw [sockets.tcp.TcpSockets.free_row_loop.eq_def]
    split
    · next more =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at more
      have inside : at_.val < rows.val := more.1
      obtain ⟨next, added, one⟩ := Loop.loopIndex_next at_ rows more.1
      obtain ⟨held, sizes⟩ := tcpSockets_buffer_sizes_returns (table := table) laws at_
      obtain ⟨yes, free, -⟩ := tcpSockets_free_iff (table := table) (at_ := at_) read
      have goes := ih (rows.val - next.val) (by omega) next (distance := rfl)
      have pass := walked.pass one sizes
      have most : fewest.val ≤ Usize.max := by scalar_tac
      have octets := saturating_add_val held.receive_bytes held.send_bytes
      simp only [sizes, free, lift, added, Std.bind_ok]
      split
      · next isFree =>
        subst isFree
        split
        · next receives =>
          split
          · next sends =>
            split
            · next fewer =>
              have fewer : (core.num.Usize.saturating_add held.receive_bytes held.send_bytes).val < fewest.val := fewer
              rw [Std.bind_ok]
              exact goes _ _ (walked.take one sizes
                ⟨⟨rows, counted, inside⟩, free, held, sizes, receives, sends, by omega⟩
                (by simp only [BufferSizes.octets]; omega) fewer)
            · next many =>
              have many : ¬ (core.num.Usize.saturating_add held.receive_bytes held.send_bytes).val < fewest.val := many
              rw [Std.bind_ok]
              exact goes _ _ (pass fun _ => by simp only [BufferSizes.octets]; omega)
          · next short =>
            rw [Std.bind_ok]
            exact goes _ _ (pass fun suits => by
              obtain ⟨_, again, -, enough, -⟩ := suits.holds
              cases Library.ok_inj (sizes.symm.trans again)
              exact (short enough).elim)
        · next short =>
          rw [Std.bind_ok]
          exact goes _ _ (pass fun suits => by
            obtain ⟨_, again, enough, -⟩ := suits.holds
            cases Library.ok_inj (sizes.symm.trans again)
            exact (short enough).elim)
      · next used =>
        rw [Std.bind_ok]
        exact goes _ _ (pass fun suits => (used (Library.ok_inj (free.symm.trans suits.free))).elim)
    · next stops =>
      refine ⟨found, rfl, ?_⟩
      -- A row that suits and was not passed has as many octets as were asked for, and the walk went on for fewer.
      have rest {i : Usize} (suits : TcpRowSuits tcp table least i) (past : at_.val ≤ i.val) :
          fewest.val ≤ least.octets := by
        obtain ⟨_, again, inside⟩ := suits.inside
        cases Library.ok_inj (counted.symm.trans again)
        by_contra more
        refine stops ?_
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨show at_.val < rows.val by omega, ?_⟩
        show (core.num.Usize.saturating_add least.receive_bytes least.send_bytes).val < fewest.val
        rw [saturating_add_val]
        simp only [BufferSizes.octets] at more
        omega
      cases found with
      | some b =>
        obtain ⟨suits, before, held, sizes, fewest_⟩ := walked.some_ rfl
        refine { suits with first := fun {other _ has} suits again read => ?_ }
        cases Library.ok_inj (sizes.symm.trans again)
        rw [← fewest_]
        by_cases passed : other.val < at_.val
        · obtain ⟨_, is, least_⟩ := walked.passed passed suits read
          cases is
          exact least_
        · have := rest suits (by omega)
          obtain ⟨_, again, receives, sends, -⟩ := suits.holds
          cases Library.ok_inj (read.symm.trans again)
          simp only [BufferSizes.octets] at this ⊢
          omega
      | none =>
        intro i suits
        obtain ⟨_, sizes, receives, sends, small⟩ := suits.holds
        by_cases passed : i.val < at_.val
        · obtain ⟨_, is, -⟩ := walked.passed passed suits sizes
          cases is
        · have := rest suits (by omega)
          have := walked.none_ rfl
          simp only [BufferSizes.octets] at *
          omega
  unfold sockets.tcp.TcpSockets.free_row
  simp only [lift, counted, Std.bind_ok]
  exact walk 0#usize none _ ⟨fun _ => rfl, nofun, fun before => absurd before (Nat.not_lt_zero _)⟩

/-- A table with the same rows and entries has the same row to give. -/
theorem tcpSockets_free_row_congr {other : sockets.tcp.TcpSockets TM TE B G C O}
    (rows : other.host.rows = table.host.rows) (entries : other.entries = table.entries) (least : BufferSizes) :
    sockets.tcp.TcpSockets.free_row tcp other least = sockets.tcp.TcpSockets.free_row tcp table least := by
  have sizes (i) : sockets.tcp.TcpSockets.buffer_sizes tcp other i = sockets.tcp.TcpSockets.buffer_sizes tcp table i := by
    simp only [sockets.tcp.TcpSockets.buffer_sizes, TcpTop.buffer_sizes_of_rows rows]
  have free (i) : sockets.tcp.TcpSockets.free tcp other i = sockets.tcp.TcpSockets.free tcp table i := by
    simp only [sockets.tcp.TcpSockets.free, entries]
  have walk (receive send enough count : Usize) (at_ : Usize) (found : Option Usize) (fewest : Usize) :
      sockets.tcp.TcpSockets.free_row_loop tcp other receive send enough count found fewest at_ =
        sockets.tcp.TcpSockets.free_row_loop tcp table receive send enough count found fewest at_ := by
    generalize distance : count.val - at_.val = left
    induction left using Nat.strong_induction_on generalizing at_ found fewest with
    | _ left ih =>
    subst left
    rw [sockets.tcp.TcpSockets.free_row_loop.eq_def, sockets.tcp.TcpSockets.free_row_loop.eq_def tcp table]
    split
    · next more =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at more
      obtain ⟨next, added, nextVal⟩ := Loop.loopIndex_next at_ count more.1
      have inside : at_.val < count.val := more.1
      simp only [sizes, free, added, Std.bind_ok, fun found fewest => ih _ (by omega) next found fewest rfl]
    · rfl
  simp only [sockets.tcp.TcpSockets.free_row, tcpSockets_rows_eq, rows, walk]

/-- The walk stops at the first free row where that has buffers of just the sizes asked for. -/
theorem tcpSockets_free_row_first {rows : Usize} (counted : sockets.tcp.TcpSockets.rows tcp table = ok rows)
    (inside : at_.val < rows.val) (sizes : ∀ i : Usize, i.val ≤ at_.val → ∃ held, sockets.tcp.TcpSockets.buffer_sizes tcp table i = ok held)
    (exact_ : sockets.tcp.TcpSockets.buffer_sizes tcp table at_ = ok least)
    (small : least.receive_bytes.val + least.send_bytes.val < Usize.max)
    (used : ∀ i : Usize, i.val < at_.val → sockets.tcp.TcpSockets.free tcp table i = ok false)
    (free : sockets.tcp.TcpSockets.free tcp table at_ = ok true) :
    sockets.tcp.TcpSockets.free_row tcp table least = ok (some at_) := by
  have enough : (core.num.Usize.saturating_add least.receive_bytes least.send_bytes).val < core.num.Usize.MAX.val := by
    rw [saturating_add_val]
    exact (min_le_right _ _).trans_lt small
  have walk (i : Usize) (before : i.val ≤ at_.val) :
      sockets.tcp.TcpSockets.free_row_loop tcp table least.receive_bytes least.send_bytes
        (core.num.Usize.saturating_add least.receive_bytes least.send_bytes) rows none core.num.Usize.MAX i =
          ok (some at_) := by
    generalize distance : at_.val - i.val = left
    induction left using Nat.strong_induction_on generalizing i with
    | _ left ih =>
    subst left
    have here : i.val < rows.val := before.trans_lt inside
    obtain ⟨next, added, nextVal⟩ := Loop.loopIndex_next i rows here
    rw [sockets.tcp.TcpSockets.free_row_loop.eq_def, ite_eq_left (by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨here, enough⟩)]
    rcases before.lt_or_eq with less | same
    · obtain ⟨_, held⟩ := sizes i before
      simp only [held, used i less, lift, added, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
      exact ih _ (by omega) next (by omega) rfl
    · obtain rfl := UScalar.eq_of_val_eq same
      simp only [exact_, free, lift, added, Std.bind_ok, ↓reduceIte, ge_iff_le, le_refl]
      rw [ite_eq_left (show _ < core.num.Usize.MAX from enough), Std.bind_ok, uncurry_apply_pair,
        sockets.tcp.TcpSockets.free_row_loop.eq_def, ite_eq_right (by simp)]
  simp only [sockets.tcp.TcpSockets.free_row, lift, counted, Std.bind_ok]
  exact walk 0#usize (Nat.zero_le _)

end StackEffect
