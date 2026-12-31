import UdpLayer.Lemmas.Sim.Bind
import UdpLayer.Top.EachRow

/-! # A step on each socket

`EachSocket E table after n`: the first `n` rows hold sockets where they did,
each edited by `E`. `EachSocket.loop` proves it of a native loop over the rows
from what the loop does at one row. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- Each of the first `n` rows of `after` holds a socket exactly where `table`
does, `E` of the socket after and the one before. -/
structure EachSocket (E : Socket M P → Socket M P → Prop) (table after : R) (n : Usize) : Prop where
  /-- As many rows. -/
  count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count after = mem.fictionet_corelayerRowsSelf_RowsSocketInst.count table
  /-- Each row. -/
  row : ∀ i, i.val < n.val →
    (mem.fictionet_corelayerRowsSelf_RowsSocketInst.row table i = ok none ∧
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i = ok none) ∨
    ∃ old new, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row table i = ok (some old) ∧
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i = ok (some new) ∧ E new old

variable {mem} {E : Socket M P → Socket M P → Prop} {table after : R} {n i : Usize}

theorem EachSocket.mono {E' : Socket M P → Socket M P → Prop} (h : EachSocket mem E table after n)
    (weaker : ∀ new old, E new old → E' new old) : EachSocket mem E' table after n :=
  ⟨h.count, fun i inside => (h.row i inside).imp id fun ⟨old, new, was, now, edited⟩ => ⟨old, new, was, now, weaker _ _ edited⟩⟩

/-- The rows as they were, when `E` holds of a socket and itself. -/
theorem EachSocket.refl (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (same_ : ∀ sock, E sock sock) :
    EachSocket mem E table table n :=
  ⟨rfl, fun i _ => by
    obtain ⟨slot, _, access⟩ := rows.law.agree table i
    cases slot with
    | none => exact .inl ⟨access.row, access.row⟩
    | some sock => exact .inr ⟨sock, sock, access.row, access.row, same_ sock⟩⟩

/-- One socket replaced, edited by `E`, when `E` holds of a socket and itself. -/
theorem EachSocket.replaced (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (same_ : ∀ sock, E sock sock)
    {at_ : Usize} {old new : Socket M P}
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count after = mem.fictionet_corelayerRowsSelf_RowsSocketInst.count table)
    (was : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row table at_ = ok (some old))
    (now_ : ∀ i, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i =
      if i = at_ then ok (some new) else mem.fictionet_corelayerRowsSelf_RowsSocketInst.row table i) (edited : E new old) :
    EachSocket mem E table after n := by
  refine ⟨count, fun i _ => ?_⟩
  obtain ⟨slot, _, access⟩ := rows.law.agree table i
  rw [now_]
  by_cases selected : i = at_
  · subst i
    exact .inr ⟨old, new, was, ite_eq_left rfl, edited⟩
  · rw [ite_eq_right selected]
    cases slot with
    | none => exact .inl ⟨access.row, access.row⟩
    | some sock => exact .inr ⟨sock, sock, access.row, access.row, same_ sock⟩

/-- One socket written back. -/
theorem EachSocket.write (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (same_ : ∀ sock, E sock sock)
    {at_ : Usize} {old new : Socket M P} {put : Option (Socket M P) → R}
    (edit : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut table at_ = ok (some old, put)) (edited : E new old) :
    EachSocket mem E table (put (some new)) n := by
  obtain ⟨count, now_⟩ := rows.law.write table at_ old put edit new
  obtain ⟨_, _, access⟩ := rows.law.agree table at_
  cases Library.ok_inj (edit.symm.trans access.row_mut)
  exact .replaced rows same_ count access.row now_ edited

/-- The socket before a step at a row that holds one after it. -/
theorem EachSocket.back {new : Socket M P} (h : EachSocket mem E table after n)
    (inside : i.val < n.val) (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i = ok (some new)) :
    ∃ old, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row table i = ok (some old) ∧ E new old := by
  rcases h.row i inside with ⟨_, none_⟩ | ⟨old, new', before, now, edited⟩
  · rw [none_] at read; cases Library.ok_inj read
  · obtain rfl := Option.some.inj (Library.ok_inj (now.symm.trans read))
    exact ⟨old, before, edited⟩

/-- And after it, at a row that held one before. -/
theorem EachSocket.forward {old : Socket M P} (h : EachSocket mem E table after n)
    (inside : i.val < n.val) (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row table i = ok (some old)) :
    ∃ new, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i = ok (some new) ∧ E new old := by
  rcases h.row i inside with ⟨none_, _⟩ | ⟨old', new, before, now, edited⟩
  · rw [none_] at read; cases Library.ok_inj read
  · obtain rfl := Option.some.inj (Library.ok_inj (before.symm.trans read))
    exact ⟨new, now, edited⟩

/-- A row with no socket after a step had none before. -/
theorem EachSocket.empty (h : EachSocket mem E table after n)
    (inside : i.val < n.val) (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i = ok none) :
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row table i = ok none := by
  rcases h.row i inside with ⟨before, _⟩ | ⟨_, _, _, now, _⟩
  · exact before
  · rw [now] at read; cases Library.ok_inj read

/-- `EachSocket` of all the rows there are says it of every row. -/
theorem EachSocket.rows (h : EachSocket mem E table after n) (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (size : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count table = ok n) : EachRow mem (fun old new => E new old) table after where
  count := h.count
  none_ i read := by
    by_cases inside : i.val < n.val
    · rcases h.row i inside with ⟨_, now_⟩ | ⟨_, _, was, _⟩
      · exact now_
      · cases Library.ok_inj (read.symm.trans was)
    · exact laws.past _ n i (h.count.trans size) (Nat.le_of_not_lt inside)
  some_ i old read := h.forward (Nat.lt_of_not_le fun past => nomatch Library.ok_inj ((laws.past _ n i size past).symm.trans read)) read

/-- **A native loop over the rows** that passes a row without a socket by and
edits a socket `Q` holds of by `E`. -/
theorem EachSocket.loop {Q : Socket M P → Prop} (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {loop : R → Usize → Result R} (stop : ∀ table at_, ¬ at_ < n → loop table at_ = ok table)
    (skip : ∀ table at_ next back, at_ < n → at_ + 1#usize = ok next →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut table at_ = ok (none, back) →
      loop table at_ = loop (back none) next)
    (edit : ∀ old, Q old → ∃ new, E new old ∧ ∀ table at_ next back, at_ < n → at_ + 1#usize = ok next →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut table at_ = ok (some old, back) →
      loop table at_ = loop (back (some new)) next)
    (holds : ∀ i sock, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row table i = ok (some sock) → Q sock) :
    ∃ after, loop table 0#usize = ok after ∧ EachSocket mem E table after n := by
  suffices go : ∀ (left : Nat) (at_ : Usize) (table : R), n.val - at_.val = left →
      (∀ i sock, at_.val ≤ i.val → i.val < n.val →
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row table i = ok (some sock) → Q sock) →
      ∃ after, loop table at_ = ok after ∧
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.count after = mem.fictionet_corelayerRowsSelf_RowsSocketInst.count table ∧
        (∀ i, i.val < at_.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i =
          mem.fictionet_corelayerRowsSelf_RowsSocketInst.row table i) ∧
        ∀ i, at_.val ≤ i.val → i.val < n.val →
          (mem.fictionet_corelayerRowsSelf_RowsSocketInst.row table i = ok none ∧
            mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i = ok none) ∨
          ∃ old new, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row table i = ok (some old) ∧
            mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i = ok (some new) ∧ E new old by
    obtain ⟨after, run, count, _, each⟩ := go _ 0#usize table rfl fun i sock _ => holds i sock
    exact ⟨after, run, count, fun i => each i (by simp)⟩
  intro left
  induction left with
  | zero => exact fun at_ table done _ => ⟨table, stop table at_ (by scalar_tac), rfl, fun _ _ => rfl, fun i _ _ => by omega⟩
  | succ left ih =>
    intro at_ table more holds
    have inside : at_ < n := by scalar_tac
    obtain ⟨next, advance, value⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
    have one : (1#usize).val = 1 := rfl
    rw [one] at value
    obtain ⟨slot, back, access⟩ := rows.law.agree table at_
    -- The loop goes on from a table that is edited at `at_` alone.
    obtain ⟨table', slot', run, size, read, here⟩ : ∃ table' slot', loop table at_ = loop table' next ∧
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.count table' = mem.fictionet_corelayerRowsSelf_RowsSocketInst.count table ∧
        (∀ i, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row table' i =
          if i = at_ then ok slot' else mem.fictionet_corelayerRowsSelf_RowsSocketInst.row table i) ∧
        ((slot = none ∧ slot' = none) ∨ ∃ old new, slot = some old ∧ slot' = some new ∧ E new old) := by
      cases slot with
      | none =>
        have run := skip table at_ next back inside advance access.row_mut
        rw [rows.none_back table at_ back access.row_mut] at run
        refine ⟨table, none, run, rfl, fun i => ?_, .inl ⟨rfl, rfl⟩⟩
        split
        · next e => rw [e, access.row]
        · rfl
      | some old =>
        obtain ⟨new, edited, run⟩ := edit old (holds at_ old (le_refl _) inside access.row)
        have written := rows.law.write table at_ old back access.row_mut new
        exact ⟨_, some new, run table at_ next back inside advance access.row_mut, written.count, written.rows,
          .inr ⟨old, new, rfl, rfl, edited⟩⟩
    have other {i : Usize} (e : i.val ≠ at_.val) : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row table' i =
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row table i := by
      rw [read, ite_eq_right fun same_ => e (congrArg UScalar.val same_)]
    obtain ⟨after, tail, count, before, rest⟩ := ih next table' (by omega) fun i sock above below at_i =>
      holds i sock (by omega) below ((other (by omega)).symm.trans at_i)
    refine ⟨after, run.trans tail, count.trans size, fun i below => (before i (by omega)).trans (other (by omega)),
      fun i above below => ?_⟩
    by_cases e : i = at_
    · subst i
      rw [before at_ (by omega), read, ite_eq_left rfl, access.row]
      rcases here with ⟨rfl, rfl⟩ | ⟨old, new, rfl, rfl, edited⟩
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨old, new, rfl, rfl, edited⟩
    · have apart : i.val ≠ at_.val := fun same_ => e (UScalar.eq_of_val_eq same_)
      rw [← other apart]
      exact rest i (by omega) below

end UdpLayerSim
