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
    (cleared : ClearsWaits mem before after es)
    (here : ∀ row, SlotSome mem after at_ row → slotRecordId at_ row ∈ HostForm.names (toHostLog log) →
      ∃ old, SlotSome mem before at_ old ∧ SameHolder old { row with orphaned := old.orphaned }) :
    WaitersHeld mem after (log ++ es) :=
  held.step quiet fun i row slot live named => by
    by_cases at_place : i = at_
    · subst at_place
      obtain ⟨old, prior, same⟩ := here row slot named
      exact ⟨old, prior, same.told i live (cleared i old row prior slot (same.id_eq i) live)⟩
    · obtain ⟨old, prior, same⟩ := others.back i row at_place slot
      exact ⟨old, prior, same.told i live (cleared i old row prior slot (same.id_eq i) live)⟩

theorem WaitersHeld.of_callRows (held : WaitersHeld mem before log)
    (quiet : ∀ token nm, .resolution (.waiting token (some nm)) ∉ es)
    (below : ∀ i g, tcpNameId { row := i, generation := g } ∈ HostForm.names (toHostLog log) →
      0 < g.val ∧ g.val ≤ before.generation.val) {call answer}
    (rows : CallRows mem before after call answer) (markers : CallWaitersKept mem before after) :
    WaitersHeld mem after (log ++ es) :=
  held.step quiet fun i row slot live named => by
    have older := (below i row.generation named).2
    have keep {old : conn.Conn Bf Rn} (prior : SlotSome mem before i old)
        (same : HeldAs old row) : ∃ old, SlotSome mem before i old ∧
          slotRecordId i row = slotRecordId i old ∧ old.incarnation.state ≠ .Closed ∧
          MarkTold es (slotRecordId i row) old.incarnation.wait_v6 row.incarnation.wait_v6 :=
      ⟨old, prior, same.id_eq i, fun over => live (same.closed over), .kept (markers i old row prior slot older live)⟩
    cases rows with
    | kept rows _ _ =>
      obtain ⟨old, prior, same, _⟩ := rows.back i row slot
      exact keep prior same.toHeldAs
    | @opened at_ next fresh _ later others there holder _ =>
      by_cases at_place : i = at_
      · subst at_place
        obtain rfl := SlotSome.unique slot there
        have number : row.generation.val = next.val := congrArg (·.1) holder
        omega
      · obtain ⟨old, prior, same⟩ := others.back i row at_place slot
        exact keep prior same.toHeldAs
    | @released who old picked _ _ others prior _ there holder _ =>
      by_cases at_place : i = who.row
      · subst i
        obtain rfl := SlotSome.unique slot there
        have same := SameHolder.of_waiter holder.2
        exact ⟨_, prior, same.id_eq _, fun over => live (same.closed over),
          .kept (markers _ _ _ prior slot older live)⟩
      · obtain ⟨old, prior, same⟩ := others.back i row at_place slot
        exact keep prior same.toHeldAs

theorem Cleared.clearsWaits (cleared : Cleared mem at_ before after) : ClearsWaits mem before after es := by
  intro i old row prior slot _ live changed
  by_cases here : i = at_
  · subst here
    exact (live (cleared.closed row slot)).elim
  · cases SlotSome.unique prior ((cleared.elsewhere i row here).mp slot)
    exact (changed rfl).elim

theorem WaitersHeld.of_settle (held : WaitersHeld mem before log)
    (quiet : ∀ token nm, .resolution (.waiting token (some nm)) ∉ es)
    (below : ∀ i g, tcpNameId { row := i, generation := g } ∈ HostForm.names (toHostLog log) →
      0 < g.val ∧ g.val ≤ before.generation.val)
    (rows : RowsKept mem before after ∨ Cleared mem at_ before after)
    (returns : ClearsWaits mem before after es) : WaitersHeld mem after (log ++ es) := by
  rcases rows with rows | cleared
  · exact held.of_rowsKept quiet rows returns
  · refine held.of_but quiet cleared.others returns fun row slot named => ?_
    have given := (below at_ row.generation named).1
    rw [(cleared.fresh row slot).1] at given
    exact absurd given (by decide)

end TcpLayerTopJoin
