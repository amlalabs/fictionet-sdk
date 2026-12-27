import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Top.Join.NamesGiven

/-! # What the log says of the name a row holds

No OPEN gave the row's place a later name than the one the row holds, a row is released when the
application released its name, and a row that is not released and whose record was given up, as after an
ABORT, is CLOSED with nothing unread. All
three stay true while no OPEN, no RELEASE and no ABORT is on the place (`RowNamed.of_same`). -/

open Aeneas Aeneas.Std fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

/-- The application released the name `nm` in the log `l`: its RELEASE is there. -/
def NameReleased {Message : Type} (l : List (CallsEv Message)) (nm : Nat) : Prop :=
  ∃ x ∈ subLog nm (toHostLog l), ∃ t, x.ev = .entry (.user t .release)

/-- No event of `es` gives up the record of `nm`. -/
def NoneGiveUp {Message : Type} (es : List (CallsEv Message)) (nm : Nat) : Prop :=
  ∀ x ∈ subLog nm (toHostLog es), ∀ e, x.ev = .entry e → Entry.discards e = false

/-- The name of the row `row` at `i`, against the log. -/
structure RowNamed {Bf Rn : Type} (l : List (CallsEv Msg)) (i : Usize) (row : conn.Conn Bf Rn) : Prop where
  latest : row.generation ≠ 0#u64 → ∀ later, NameGiven l later → nameRow later = i.val →
    later ≤ slotRecordId i row
  /-- A row is released exactly when the application released its name. -/
  released : row.orphaned = true ↔ NameReleased l (slotRecordId i row)
  /-- An ABORT closes the row and flushes what it has unread, and a RELEASE leaves it released. -/
  kept : row.generation ≠ 0#u64 → row.orphaned = false →
    RecordGivenUp (subLog (slotRecordId i row) (toHostLog l)) →
    row.incarnation.state = .Closed ∧ row.recv_buffer.len = 0#usize

variable {Bf Rn : Type} {l es : List (CallsEv Msg)} {i : Usize} {old row : conn.Conn Bf Rn} {nm : Nat}

theorem NoneGiveUp.nil : NoneGiveUp ([] : List (CallsEv Msg)) nm := fun _ member => nomatch member

/-- What gave up a record that `es` does not give up is in the log before. -/
theorem NoneGiveUp.before (none_ : NoneGiveUp es nm)
    (gone : RecordGivenUp (subLog nm (toHostLog (l ++ es)))) : RecordGivenUp (subLog nm (toHostLog l)) := by
  obtain ⟨early, x, late, split, ⟨e, is, gives⟩, closed⟩ := gone
  rw [subLog_hostLog_append] at split
  obtain ⟨more, rfl, rest⟩ | ⟨more, rest, last⟩ := List.append_eq_append_iff.mp split
  · have := none_ x (by rw [rest]; simp) e is
    rw [gives] at this; cases this
  · cases more with
    | nil =>
      have := none_ x (by rw [List.nil_append] at last; rw [← last]; simp) e is
      rw [gives] at this; cases this
    | cons first more =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj last
      exact ⟨early, x, more, rest, ⟨e, is, gives⟩, fun y member => closed y (List.mem_append_left _ member)⟩

theorem nameReleased_append :
    NameReleased (l ++ es) nm ↔ NameReleased l nm ∨ NameReleased es nm := by
  unfold NameReleased
  rw [subLog_hostLog_append]
  simp only [List.mem_append, or_and_right, exists_or]

/-- The released name of a record, as the reading of its events says it (`releasedIn`). -/
theorem NameReleased.releasedIn (gone : NameReleased l nm) :
    releasedIn ((subLog nm (toHostLog l)).map Tagged.ev) = true := by
  obtain ⟨x, member, t, is⟩ := gone
  have listed := List.cons_subset.mpr ⟨List.mem_map.mpr ⟨x, member, is⟩, List.nil_subset _⟩
  exact List.any_eq_true.mpr ⟨.user t .release, Uniq.entries_subset listed List.mem_cons_self, rfl⟩

/-- Events that give up no record release no name. -/
theorem NoneGiveUp.unreleased (none_ : NoneGiveUp es nm) : ¬ NameReleased es nm := fun ⟨x, member, _, is⟩ =>
  nomatch none_ x member _ is

theorem slotRecordId_ne_zero (numbered : row.generation ≠ 0#u64) : slotRecordId i row ≠ 0 := fun zero =>
  numbered <| UScalar.eq_of_val_eq <| by
    unfold slotRecordId tcpNameId at zero
    have : (0#u64).val = 0 := rfl
    dsimp only at zero
    omega

private theorem RowNamed.latest_append (named : RowNamed l i old) (same : row.generation = old.generation)
    (quiet : ∀ later, nameRow later = i.val → ¬ NameGiven es later) (numbered : row.generation ≠ 0#u64)
    (later : Nat) (given : NameGiven (l ++ es) later) (place : nameRow later = i.val) :
    later ≤ slotRecordId i old :=
  named.latest (same ▸ numbered) later ((nameGiven_append.mp given).resolve_right (quiet later place)) place

/-- The frame: the row keeps its name and its release, a CLOSED row stays CLOSED, with nothing
unread if it had nothing unread, no OPEN and no RELEASE is on the place, and only a step that leaves the
row CLOSED with nothing unread gives the record up. -/
theorem RowNamed.of_same (named : RowNamed l i old) (same : row.generation = old.generation)
    (owned : row.orphaned = old.orphaned)
    (closed : old.incarnation.state = .Closed → row.incarnation.state = .Closed)
    (drained : old.incarnation.state = .Closed → old.recv_buffer.len = 0#usize → row.recv_buffer.len = 0#usize)
    (quiet : ∀ later, nameRow later = i.val → ¬ NameGiven es later)
    (unreleased : ¬ NameReleased es (slotRecordId i old))
    (none_ : slotRecordId i old ≠ 0 → ¬ (row.incarnation.state = .Closed ∧ row.recv_buffer.len = 0#usize) →
      NoneGiveUp es (slotRecordId i old)) :
    RowNamed (l ++ es) i row := by
  have id_ : slotRecordId i row = slotRecordId i old := by unfold slotRecordId; rw [same]
  refine ⟨fun numbered => ?_, ?_, fun numbered free gone => ?_⟩
  · rw [id_]; exact named.latest_append same quiet numbered
  · rw [id_, owned, named.released, nameReleased_append]
    exact ⟨.inl, fun gone => gone.resolve_right unreleased⟩
  · rw [id_] at gone
    have numbered' : old.generation ≠ 0#u64 := same ▸ numbered
    by_contra left
    obtain ⟨was, empty⟩ := named.kept numbered' (owned.symm.trans free) ((none_ (slotRecordId_ne_zero numbered') left).before gone)
    exact left ⟨closed was, drained was empty⟩

/-- The row of a RELEASE that is taken. -/
theorem RowNamed.of_released (named : RowNamed l i old) (same : row.generation = old.generation)
    (quiet : ∀ later, nameRow later = i.val → ¬ NameGiven es later) (gone : row.orphaned = true)
    (logged : NameReleased es (slotRecordId i old)) : RowNamed (l ++ es) i row := by
  have id_ : slotRecordId i row = slotRecordId i old := by unfold slotRecordId; rw [same]
  refine ⟨fun numbered => ?_, ⟨fun _ => ?_, fun _ => gone⟩, fun _ owned => nomatch gone.symm.trans owned⟩ <;>
    rw [id_]
  · exact named.latest_append same quiet numbered
  · exact nameReleased_append.mpr (.inr logged)

/-- A row without a name that is not released. -/
theorem RowNamed.of_fresh (unnamed : row.generation = 0#u64) (owned : row.orphaned = false)
    (unreleased : ¬ NameReleased l (slotRecordId i row)) : RowNamed l i row :=
  ⟨fun given => (given unnamed).elim,
    ⟨fun gone => (nomatch gone.symm.trans owned), fun gone => (unreleased gone).elim⟩,
    fun given => (given unnamed).elim⟩

/-- A name of the place `i` is a generation there. -/
theorem name_of_place (place : nameRow nm = i.val) : ∃ g : U64, nm = tcpNameId { row := i, generation := g } := by
  refine ⟨UScalar.ofNatCore (nm % 2 ^ 64) (Nat.mod_lt _ (by decide)), ?_⟩
  unfold nameRow at place
  unfold tcpNameId
  rw [UScalar.ofNatCore_val_eq, ← place]
  exact (Nat.div_add_mod' nm (2 ^ 64)).symm

/-- An OPEN gives the row a name above those of the log. -/
theorem RowNamed.of_opened {bound : Nat}
    (below : ∀ g, tcpNameId { row := i, generation := g } ∈ HostForm.names (toHostLog l) → g.val ≤ bound)
    (above : bound < row.generation.val) (single : ∀ later, NameGiven es later → later = slotRecordId i row)
    (owned : row.orphaned = false) (none_ : NoneGiveUp es (slotRecordId i row)) : RowNamed (l ++ es) i row := by
  have fresh : ∀ x, x ∉ subLog (slotRecordId i row) (toHostLog l) := fun x member => by
    have := below row.generation (mem_names_of_conn_mem (Uniq.mem_subLog member))
    omega
  refine ⟨fun _ later given place => ?_, ⟨fun gone => (nomatch gone.symm.trans owned), fun gone => ?_⟩,
    fun _ _ gone => ?_⟩
  · rcases nameGiven_append.mp given with was | now
    · obtain ⟨g, rfl⟩ := name_of_place place
      have := below g (mem_names_of_nameGiven was)
      unfold slotRecordId tcpNameId
      dsimp only
      omega
    · exact (single later now).le
  · obtain ⟨x, member, _⟩ := (nameReleased_append.mp gone).resolve_right none_.unreleased
    exact (fresh x member).elim
  · obtain ⟨early, x, late, split, _⟩ := none_.before gone
    exact (fresh x (by rw [split]; simp)).elim

end TcpLayerTopJoin
