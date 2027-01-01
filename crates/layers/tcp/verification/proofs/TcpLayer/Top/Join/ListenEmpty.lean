import TcpLayer.Top.Join.NamesSettle

/-! # A row in LISTEN has nothing to send

A SEND is refused in LISTEN, and a row that returns to LISTEN from SYN-RECEIVED lost what the user queued there
(`Conn::listen_again`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec.HostCalls (RowPlaces)
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {before after : Tcp M Bf Rn Rw Ow}
  {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)} {sizes : Option RowPlaces}

/-- No row of the host is in LISTEN with something to send. -/
def ListensEmpty (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) : Prop :=
  ∀ i row, SlotSome mem s i row → TcpEffect.ListenEmpty row

theorem ListensEmpty.of_holders (empty : ListensEmpty mem before) (kept : HoldersKept mem before after) :
    ListensEmpty mem after := fun i row slot => by
  obtain ⟨old, prior, same⟩ := kept.back i row slot
  exact same.listening (empty i old prior)

private theorem ListensEmpty.of_but (empty : ListensEmpty mem before) {place : Usize}
    (others : RowsKeptBut mem place before after)
    (here : ∀ row, SlotSome mem after place row → TcpEffect.ListenEmpty row) : ListensEmpty mem after :=
  fun i row slot => by
    by_cases at_ : i = place
    · subst at_
      exact here row slot
    · obtain ⟨old, prior, same⟩ := others.back i row at_ slot
      exact same.listening (empty i old prior)

/-- A host call. -/
theorem ListensEmpty.of_call (empty : ListensEmpty mem before) {call answer}
    (rows : CallRows mem before after call answer) : ListensEmpty mem after := by
  cases rows with
  | kept rows _ _ => exact empty.of_holders rows.holders
  | opened _ _ others slot _ listening =>
    exact empty.of_but others fun _ found => SlotSome.unique found slot ▸ listening
  | released _ _ others prior _ slot holder _ =>
    refine empty.of_but others fun row found => ?_
    obtain rfl := SlotSome.unique found slot
    exact holder.2.listening (empty _ _ prior)

/-- A settlement: the row it clears is CLOSED. -/
theorem ListensEmpty.of_settle (laws : TcpStorageLaws mem) (empty : ListensEmpty mem before) {at_ : Usize}
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows = ok n)
    {did : Bool} (run : settleWith mem memoryOf before at_ sizes = ok (did, after)) : ListensEmpty mem after := by
  rcases settle_rows laws counted run with ⟨-, rfl, -⟩ | ⟨-, cleared, -⟩ | ⟨-, -, -, step⟩
  · exact empty
  · exact empty.of_but cleared.others fun row slot listening =>
      nomatch (cleared.closed row slot).symm.trans listening
  · exact empty.of_holders step.kept.holders

end TcpLayerTopJoin
