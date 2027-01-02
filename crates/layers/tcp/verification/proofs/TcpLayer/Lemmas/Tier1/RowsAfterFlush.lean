import TcpLayer.Effect.Tcp.FlushRowReset
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Effect.Tcp.ResetsFirst
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Top.StorageLaws

/-! # The rows after the resets before a SYN are in the queue

`Tcp::flush_row_reset` takes the reset from one row and changes nothing else that a row holds but its mark of work.
So the pairs in use after `Tcp::flush_resets_first` are those in use before it. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerFlushRowReset TcpLayerTopInv TcpLayerTopHandshakeSpecs

set_option autoImplicit false

namespace TcpLayerTier1

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s t : Tcp M Bf Rn Rw Ow} {i at_ : Usize}
  {ends : conn.Ends}

/-- From `s` to `t` the host gave no name and no place changed but by the move of its reset to the queue. -/
structure ResetsTaken (mem : memory.Memory M Bf Rn Rw Ow) (s t : Tcp M Bf Rn Rw Ow) : Prop where
  count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t.rows =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows
  generation : t.generation = s.generation
  row : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j ∨
    ∃ c, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some c) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t.rows j = ok (some (flushed c))

/-- The place `j` holds no row that owes a reset. -/
def OwesNone (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (j : Usize) : Prop :=
  ∀ c, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some c) → c.reset = .None

theorem flushed_flushed (c : conn.Conn Bf Rn) : flushed (flushed c) = flushed c := by
  unfold flushed; dsimp only; split <;> rfl

theorem ResetsTaken.trans {a b c : Tcp M Bf Rn Rw Ow} (first : ResetsTaken mem a b) (second : ResetsTaken mem b c) :
    ResetsTaken mem a c where
  count := second.count.trans first.count
  generation := second.generation.trans first.generation
  row j := by
    rcases second.row j with same | ⟨d, read, last⟩
    · rw [same]; exact first.row j
    · rcases first.row j with same | ⟨d', read', mid⟩
      · exact .inr ⟨d, same ▸ read, last⟩
      · obtain rfl := Option.some.inj (Library.ok_inj (mid.symm.trans read))
        exact .inr ⟨d', read', flushed_flushed d' ▸ last⟩

/-- A row after the step is the row before it, or that row with its reset taken. -/
theorem ResetsTaken.back {j : Usize} {c : conn.Conn Bf Rn} (step : ResetsTaken mem s t) (slot : SlotSome mem t j c) :
    ∃ old, SlotSome mem s j old ∧ (c = old ∨ c = flushed old) := by
  obtain ⟨count, counted, inside, read⟩ := slot
  rcases step.row j with same | ⟨d, before, after⟩
  · exact ⟨c, ⟨count, step.count.symm.trans counted, inside, same.symm.trans read⟩, .inl rfl⟩
  · exact ⟨d, ⟨count, step.count.symm.trans counted, inside, before⟩,
        .inr (Option.some.inj (Library.ok_inj (read.symm.trans after)))⟩

/-- The rows keep their states and their sockets, so no pair of sockets comes into use. -/
theorem ResetsTaken.no_conflict (laws : TcpStorageLaws mem) (step : ResetsTaken mem s t) {count : Usize}
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (free : Tcp.connect_conflicts mem s at_ ends = ok false) : Tcp.connect_conflicts mem t at_ ends = ok false := by
  obtain ⟨before, run, was⟩ := connect_conflicts_spec laws.rows s count counted at_ ends
  cases Library.ok_inj (run.symm.trans free)
  obtain ⟨after, run', is⟩ := connect_conflicts_spec laws.rows t count (step.count.trans counted) at_ ends
  cases after with
  | false => exact run'
  | true =>
    obtain ⟨j, row, other, ⟨n, counted', inside, read⟩, four, same⟩ := is.mp rfl
    refine nomatch was.mpr ?_
    rcases step.row j with kept | ⟨d, before, last⟩
    · exact ⟨j, row, other, ⟨n, step.count ▸ counted', inside, kept ▸ read⟩, four, same⟩
    · obtain rfl := Option.some.inj (Library.ok_inj (last.symm.trans read))
      exact ⟨j, d, other, ⟨n, step.count ▸ counted', inside, before⟩, four, same⟩

/-- A segment is for the same row as before. -/
theorem ResetsTaken.find_for (step : ResetsTaken mem s t) {network : fictionet_proto_tcp.segment.Network}
    {source destination : U16} {found : Option Usize} (run : Tcp.find_for mem t network source destination = ok found) :
    Tcp.find_for mem s network source destination = ok found := by
  have answers : TcpLayerFindFor.Answers mem t.rows network source destination =
      TcpLayerFindFor.Answers mem s.rows network source destination := by
    funext j answer
    unfold TcpLayerFindFor.Answers
    obtain same | ⟨_, before, after⟩ := step.row j
    · rw [same]
    · simp [before, after]
      rfl
  have unbound : TcpLayerFindFor.Unbound mem t.rows = TcpLayerFindFor.Unbound mem s.rows := by
    funext j
    unfold TcpLayerFindFor.Unbound
    obtain same | ⟨_, before, after⟩ := step.row j
    · rw [same]
    · simp [before, after, flushed]
  obtain ⟨count, counted, picks⟩ := (TcpLayerFindFor.find_for_effect ..).mp run
  exact (TcpLayerFindFor.find_for_effect ..).mpr ⟨count, step.count.symm.trans counted, by rwa [← answers, ← unbound]⟩

theorem resetsTaken_of_flush (laws : TcpStorageLaws mem) (run : Tcp.flush_row_reset mem s i = ok t) :
    ResetsTaken mem s t ∧ OwesNone mem t i := by
  obtain ⟨_, _, read, slot⟩ := laws.rows.1 s.rows i
  cases (flush_row_reset_effect mem s i t).mp run with
  | vacant slot' =>
    cases Library.ok_inj (slot.symm.trans slot')
    have same := laws.rows.2.2.2 _ _ _ slot
    exact ⟨⟨congrArg _ same, rfl, fun j =>
      .inl (congrArg (mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row · j) same)⟩,
      fun c there => by rw [same, read] at there; cases Library.ok_inj there⟩
  | @quiet c _ slot' none_ =>
    cases Library.ok_inj (slot.symm.trans slot')
    obtain ⟨count, back⟩ := laws.rows.2.1 _ _ _ _ slot c
    refine ⟨⟨count, rfl, fun j => .inl ?_⟩, fun d there => ?_⟩
    · rw [back j]; split
      · rename_i here; rw [here, read]
      · rfl
    · rw [back i, ite_eq_left rfl] at there
      obtain rfl := Option.some.inj (Library.ok_inj there); exact none_
  | @owed c _ _ _ _ _ _ _ _ _ slot' _ owe =>
    cases Library.ok_inj (slot.symm.trans slot')
    obtain ⟨_, _, _, rfl⟩ := TcpEffect.owe_with_ts_frame mem owe
    obtain ⟨count, back⟩ := laws.rows.2.1 _ _ _ _ slot (flushed c)
    refine ⟨⟨count, rfl, fun j => ?_⟩, fun d there => ?_⟩
    · by_cases here : j = i
      · subst here; exact .inr ⟨c, read, (back j).trans (ite_eq_left rfl)⟩
      · exact .inl ((back j).trans (ite_eq_right here))
    · rw [show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row _ i = _ from back i, ite_eq_left rfl] at there
      obtain rfl := Option.some.inj (Library.ok_inj there); rfl

/-- `Tcp::flush_row_reset` leaves every other place. -/
theorem row_of_flush (laws : TcpStorageLaws mem) (run : Tcp.flush_row_reset mem s i = ok t) {j : Usize} (other : j ≠ i) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
  cases (flush_row_reset_effect mem s i t).mp run with
  | vacant slot =>
    exact congrArg (mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row · j) (laws.rows.2.2.2 _ _ _ slot)
  | quiet slot => exact ((laws.rows.2.1 _ _ _ _ slot _).2 j).trans (ite_eq_right other)
  | owed slot _ owe =>
    obtain ⟨_, _, _, rfl⟩ := TcpEffect.owe_with_ts_frame mem owe
    exact ((laws.rows.2.1 _ _ _ _ slot _).2 j).trans (ite_eq_right other)

theorem resetsTaken_of_flush_first (laws : TcpStorageLaws mem) {opens : Bool}
    (run : Tcp.flush_resets_first mem s at_ ends opens = ok t) :
    ResetsTaken mem s t :=
  TcpEffect.flush_resets_first_induct (P := ResetsTaken mem s) run
    (fun one before => before.trans (resetsTaken_of_flush laws one).1)
    (fun marked before => by obtain ⟨_, rfl⟩ := TcpEffect.owed_go_first_frame marked; exact { before with })
      ⟨rfl, rfl, fun _ => .inl rfl⟩

end TcpLayerTier1
