import TcpLayer.Top.Join.NamesSettle
import TcpLayer.Top.Join.ResolutionHost.CallRows
import TcpLayer.Top.Join.WaitersHeld

/-! # The calls of the host and a settlement keep `WaitersHeld`

An OPEN and a settlement give a place another generation: it is not one of a name in the log. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {before after : Tcp M Bf Rn Rw Ow} {log es : List (CallsEv Msg)} {at_ : Usize}

/-- The frame of a step on the place `at_`: the log names no row that is there after it, or that row
is held as before. -/
theorem WaitersHeld.of_but (held : WaitersHeld mem before log)
    (quiet : ∀ token nm, .resolution (.waiting token (some nm)) ∉ es) (others : RowsKeptBut mem at_ before after)
    (here : ∀ row, SlotSome mem after at_ row → slotRecordId at_ row ∈ HostForm.names (toHostLog log) →
      ∃ old, SlotSome mem before at_ old ∧ SameHolder old { row with orphaned := old.orphaned }) :
    WaitersHeld mem after (log ++ es) :=
  held.step quiet fun i row slot live named => by
    by_cases at_place : i = at_
    · subst at_place
      obtain ⟨old, prior, same⟩ := here row slot named
      exact ⟨old, prior, same.told i live⟩
    · obtain ⟨old, prior, same⟩ := others.back i row at_place slot
      exact ⟨old, prior, same.told i live⟩

theorem WaitersHeld.of_callRows (held : WaitersHeld mem before log)
    (quiet : ∀ token nm, .resolution (.waiting token (some nm)) ∉ es)
    (below : ∀ i g, tcpNameId { row := i, generation := g } ∈ HostForm.names (toHostLog log) →
      0 < g.val ∧ g.val ≤ before.generation.val) {call answer}
    (rows : CallRows mem before after call answer) : WaitersHeld mem after (log ++ es) := by
  cases rows with
  | kept rows _ _ => exact held.of_taken quiet rows
  | @opened _ next row _ later others slot holder _ =>
    refine held.of_but quiet others fun found there named => ?_
    obtain rfl := SlotSome.unique there slot
    have generation : found.generation = next := UScalar.eq_of_val_eq (congrArg (·.1) holder)
    have old := (below _ found.generation named).2
    rw [generation] at old
    omega
  | released _ _ others prior _ slot holder _ =>
    refine held.of_but quiet others fun found there _ => ?_
    obtain rfl := SlotSome.unique there slot
    exact ⟨_, prior, .of_waiter holder.2⟩

theorem WaitersHeld.of_settle (held : WaitersHeld mem before log)
    (quiet : ∀ token nm, .resolution (.waiting token (some nm)) ∉ es)
    (below : ∀ i g, tcpNameId { row := i, generation := g } ∈ HostForm.names (toHostLog log) →
      0 < g.val ∧ g.val ≤ before.generation.val)
    (rows : RowsKept mem before after ∨ Cleared mem at_ before after) : WaitersHeld mem after (log ++ es) := by
  rcases rows with rows | cleared
  · exact held.of_rowsKept quiet rows
  · refine held.of_but quiet cleared.others fun row slot named => ?_
    have given := (below at_ row.generation named).1
    rw [(cleared.fresh row slot).1] at given
    exact absurd given (by decide)

end TcpLayerTopJoin
