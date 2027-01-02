import TcpLayer.Top.Join.RowsKept

/-! # A step after which each connection is one that was -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s next : Tcp M Bf Rn Rw Ow}

theorem paired_iff (state : conn.State) : TcpEffect.Paired state ↔ HasFourTuple state := by
  cases state <;> simp [TcpEffect.Paired, HasFourTuple]

/-- `row` goes on with the connection that `old` held. Past the handshake it stays past it, and our SYN stays acknowledged. -/
structure Continues (old row : conn.Conn Bf Rn) : Prop where
  was : HasFourTuple old.state
  named : row.generation = old.generation
  ends : row.ends = old.ends
  forward : TcpEffect.Synchronized old.state →
    TcpEffect.Synchronized row.state ∧ (TcpEffect.SynAnswered old → TcpEffect.SynAnswered row)

theorem Continues.refl {row : conn.Conn Bf Rn} (four : HasFourTuple row.state) : Continues row row :=
  ⟨four, rfl, rfl, (⟨·, id⟩)⟩

theorem Continues.trans {old mid row : conn.Conn Bf Rn} (first : Continues old mid) (last : Continues mid row) :
    Continues old row :=
  ⟨first.was, last.named.trans first.named, last.ends.trans first.ends, fun past =>
    have ⟨mid, early⟩ := first.forward past
    (last.forward mid).imp_right (· ∘ early)⟩

/-- After a step that opens connections for the pairs `opens`, a connection was one before, or its pair is one of them. -/
theorem Continues.of_held {opens : conn.Ends → Prop} {old row : conn.Conn Bf Rn} (held : HeldAs old row)
    (pair : TcpEffect.PairKept opens (TcpEffect.pairOf row) (TcpEffect.pairOf old)) (four : HasFourTuple row.state) :
    Continues old row ∨ opens row.ends :=
  have now := (paired_iff _).mpr four
  (pair.live now).imp_left fun ⟨live, ends⟩ => ⟨(paired_iff _).mp live, held.generation, ends, fun past =>
    ((held.forward past).resolve_left now.1).imp_right (·.2.2.2)⟩

/-- Each connection of `next` was one of `s`. -/
def ConnectionsStay (mem : memory.Memory M Bf Rn Rw Ow) (s next : Tcp M Bf Rn Rw Ow) : Prop :=
  ∀ ⦃i row⦄, SlotSome mem next i row → HasFourTuple row.state → ∃ old, SlotSome mem s i old ∧ Continues old row

theorem RowsRel.connections {R : Usize → conn.Conn Bf Rn → conn.Conn Bf Rn → Prop} (rows : RowsRel mem R s next)
    (held : ∀ {i old row}, R i old row → HeldAs old row ∧
      TcpEffect.PairKept (fun _ => False) (TcpEffect.pairOf row) (TcpEffect.pairOf old)) : ConnectionsStay mem s next :=
  fun i row slot four => (rows.back i row slot).imp fun _ => .imp_right fun same =>
    (Continues.of_held (held same).1 (held same).2 four).resolve_right id

theorem RowsKept.connections (rows : RowsKept mem s next) : ConnectionsStay mem s next :=
  RowsRel.connections rows fun same => ⟨same.toHeldAs, same.pair⟩

end TcpLayerTopJoin
