import TcpLayer.Top.Join.NumbersKept

/-! # Two settlements of one place

A host may ask for a place twice: once with memory for it, and then without. Where the second is answered `false`, the
first cleared nothing, since a cleared place is over. So the two leave every row as held as one of them does. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec.HostCalls TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {before mid after : Tcp M Bf Rn Rw Ow} {at_ : Usize}
  {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)} {sizes : Option RowPlaces} {first did : Bool}

theorem settled_twice_held (laws : TcpStorageLaws mem)
    (early : settleWith mem memoryOf before at_ sizes = ok (first, mid)) (late : Tcp.settle mem mid at_ = ok (did, after)) :
    RowsHeldBut mem (fun i => did = true ∧ i = at_) before after := by
  intro i row slot other
  obtain ⟨old, prior, held⟩ := (settle_held (memoryOf := memoryOf) (sizes := none) laws late).1 i row slot other
  suffices ∃ older, SlotSome mem before i older ∧ HeldAs older old from
    this.imp fun _ found => ⟨found.1, found.2.trans held⟩
  by_cases here : i = at_
  · subst here
    have counted := prior.imp fun _ => And.left
    have before_ := counted.imp fun _ count => (TcpTop.settle_others laws early).count.symm.trans count
    rcases settle_rows laws before_ early with ⟨-, rfl, -⟩ | ⟨-, cleared, -⟩ | ⟨-, -, -, step⟩
    · exact ⟨old, prior, .refl _⟩
    · rcases settle_rows (memoryOf := memoryOf) (sizes := none) laws counted late with ⟨-, -, busy⟩ | ⟨yes, -⟩ | ⟨yes, -⟩
      · exact (busy trivial trivial ⟨old, prior.choose_spec.2.2, cleared.closed old prior, cleared.told old prior,
          .inl (cleared.unowed old prior)⟩).elim
      all_goals exact (other ⟨yes, rfl⟩).elim
    · exact step.kept.holders.back i old prior
  · exact (settle_held laws early).1 i old prior fun asked => here asked.2

#print axioms settled_twice_held

end TcpLayerTopJoin
