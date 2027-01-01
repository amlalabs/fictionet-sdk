import TcpLayer.Top.Join.NamesSettle
import TcpLayer.Top.Join.SettleRel

/-! # No row holds a name that a settlement gave up -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {before after : Tcp M Bf Rn Rw Ow} {at_ : Usize}
  {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)} {sizes : Option RowPlaces}

/-- No row of the host is in the generation of a name that the log settled. -/
def Unheld (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (log : List TcpSettleEv) : Prop :=
  ∀ i row, SlotSome mem s i row → ¬ SettledBefore log (project log).length (slotRecordId i row)

/-- The generations of the names in the log are above 0 and not above the host's. -/
def GivenBelow (s : Tcp M Bf Rn Rw Ow) (log : List TcpSettleEv) : Prop :=
  ∀ i g, tcpNameId { row := i, generation := g } ∈ HostForm.names (toHostLog (project log)) →
    0 < g.val ∧ g.val ≤ s.generation.val

variable {log es : List TcpSettleEv}

/-- A settled name is one of the log. -/
theorem SettledBefore.named {i nm : Nat} (settled : SettledBefore log i nm) :
    nm ∈ HostForm.names (toHostLog (project log)) := by
  obtain ⟨early, e, late, rfl, _, _, inside⟩ := settled
  rw [project_append, toHostLog_append]
  exact TcpLayerTopFrameToListen.mem_names_append.mpr (.inl inside)

/-- The names that more entries settle: those of the places they cleared. -/
theorem settledBefore_of_append {nm : Nat}
    (settled : SettledBefore (log ++ es) (project (log ++ es)).length nm) :
    SettledBefore log (project log).length nm ∨ ∃ e ∈ es, e.cleared = some (nameRow nm) := by
  obtain ⟨early, e, late, split, cleared, _, inside⟩ := settled
  obtain ⟨more, rfl, rest⟩ | ⟨more, rfl, rest⟩ := List.append_eq_append_iff.mp split
  · exact .inr ⟨e, by rw [rest]; simp, cleared⟩
  · cases more with
    | nil => exact .inr ⟨e, by rw [List.nil_append] at rest; rw [← rest]; simp, cleared⟩
    | cons first more =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj rest
      exact .inl ⟨early, e, more, rfl, cleared, by rw [project_append]; simp, inside⟩

/-- Entries that clear no place settle no name. -/
theorem settledBefore_of_uncleared (quiet : ∀ e ∈ es, e.cleared = none) {nm : Nat}
    (settled : SettledBefore (log ++ es) (project (log ++ es)).length nm) :
    SettledBefore log (project log).length nm :=
  (settledBefore_of_append settled).elim id fun ⟨e, member, cleared⟩ =>
    nomatch (quiet e member).symm.trans cleared

theorem Unheld.nil {s : Tcp M Bf Rn Rw Ow} : Unheld mem s [] := fun _ _ _ settled => by
  obtain ⟨early, _, _, split, _⟩ := settled
  simp at split

/-- The frame: a step in which each row keeps its generation and no place is cleared. -/
theorem Unheld.of_holders (free : Unheld mem before log) (kept : HoldersKept mem before after)
    (quiet : ∀ e ∈ es, e.cleared = none) : Unheld mem after (log ++ es) := fun i row slot settled => by
  obtain ⟨old, prior, same, _⟩ := kept.back i row slot
  have id_ : slotRecordId i row = slotRecordId i old := by unfold slotRecordId; rw [same]
  exact free i old prior (id_ ▸ settledBefore_of_uncleared quiet settled)

/-- A host call: only an OPEN gives a row another generation, one above those of the log. -/
theorem Unheld.of_call (free : Unheld mem before log) (below : GivenBelow before log) {call answer}
    (rows : CallRows mem before after call answer) (quiet : ∀ e ∈ es, e.cleared = none) :
    Unheld mem after (log ++ es) := by
  have others {place : Usize} (kept : RowsKeptBut mem place before after) {i : Usize} {row}
      (other : i ≠ place) (slot : SlotSome mem after i row) :
      ¬ SettledBefore (log ++ es) (project (log ++ es)).length (slotRecordId i row) := by
    obtain ⟨old, prior, same⟩ := kept.back i row other slot
    rw [same.id_eq i]
    exact fun settled => free i old prior (settledBefore_of_uncleared quiet settled)
  cases rows with
  | kept rows _ _ => exact free.of_holders rows.holders quiet
  | @opened place next row answered later rest slot holder _ =>
    intro i found there
    by_cases here : i = place
    · subst here
      obtain rfl := SlotSome.unique there slot
      intro settled
      have generation : found.generation = next := UScalar.eq_of_val_eq (congrArg (·.1) holder)
      have old := (below i found.generation (settledBefore_of_uncleared quiet settled).named).2
      rw [generation] at old
      omega
    · exact others rest here there
  | @released who old row asked answered rest prior named slot holder shut =>
    intro i found there
    by_cases here : i = who.row
    · subst here
      obtain rfl := SlotSome.unique there slot
      have same : slotRecordId who.row found = slotRecordId who.row old := by
        unfold slotRecordId
        rw [show found.generation = old.generation from UScalar.eq_of_val_eq holder.2.generation]
      rw [same]
      exact fun settled => free _ old prior (settledBefore_of_uncleared quiet settled)
    · exact others rest here there

/-- A settlement: the row of the place it cleared has no generation, and a name of the log has one. A place that rests
keeps its name. -/
theorem Unheld.of_settle (laws : TcpStorageLaws mem) (free : Unheld mem before log)
    (below : GivenBelow after (log ++ es))
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows = ok n)
    {did : Bool} (run : settleWith mem memoryOf before at_ sizes = ok (did, after))
    (cleared : ∀ e ∈ es, ∀ place, e.cleared = some place →
      did = true ∧ place = at_.val ∧ ¬ PlaceRests mem before at_) :
    Unheld mem after (log ++ es) := by
  intro i row slot settled
  rcases settle_rows laws counted run with ⟨rfl, rfl, -⟩ | ⟨rfl, over, -⟩ | ⟨rfl, -, rests, step⟩
  · refine free i row slot (settledBefore_of_uncleared (fun e member => ?_) settled)
    cases place : e.cleared with
    | none => rfl
    | some _ => exact nomatch (cleared e member _ place).1
  · by_cases here : i = at_
    · subst here
      have := (below i row.generation settled.named).1
      rw [(over.fresh row slot).1] at this
      exact absurd this (by decide)
    · obtain ⟨old, prior, same⟩ := over.others.back i row here slot
      rw [same.id_eq i] at settled
      rcases settledBefore_of_append settled with was | ⟨e, member, place⟩
      · exact free i old prior was
      · have was := (cleared e member _ place).2.1
        rw [slotRecordId_row] at was
        exact here (UScalar.eq_of_val_eq was)
  · refine free.of_holders step.kept.holders (fun e member => ?_) i row slot settled
    cases place : e.cleared with
    | none => rfl
    | some _ => exact ((cleared e member _ place).2.2 rests).elim

/-- The clause can fail: a settlement logged for a place whose row keeps its generation breaks it. -/
theorem Unheld.control {row : conn.Conn Bf Rn} (slot : SlotSome mem before at_ row)
    (named : slotRecordId at_ row ∈ HostForm.names (toHostLog (project log))) :
    ¬ Unheld mem before (log ++ [.settleClean at_.val sizes]) := fun free => by
  refine free at_ row slot ⟨log, _, [], rfl, ?_, by rw [project_append]; simp, named⟩
  rw [slotRecordId_row]; rfl

end TcpLayerTopJoin
