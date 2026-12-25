import CoreProofs.Lemmas.RowsAgree
import TcpLayer.Effect.Tcp.HeldTextWaits

/-! # `Tcp::held_text_waits` on two tables that read the same -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines.Storage (RowsAgree RowsLawful)

set_option autoImplicit false

namespace TcpLayerSameRows

variable {M B G C O : Type} {tcp : memory.Memory M B G C O}

local notation "rowOps" => tcp.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- The call runs on both tables and leaves tables that read the same. -/
theorem tcp_held_text_waits_rows (law : RowsLawful rowOps) {host next : Tcp M B G C O} {other : C} {now : U64}
    (same : RowsAgree rowOps host.rows other) (run : Tcp.held_text_waits tcp host now = ok next) :
    ∃ written, Tcp.held_text_waits tcp { host with rows := other } now = ok { next with rows := written } ∧
      RowsAgree rowOps next.rows written := by
  cases (TcpEffect.held_text_waits_effect tcp).mp run with
  | timed timed => exact ⟨other, (TcpEffect.held_text_waits_effect tcp).mpr (.timed timed), same⟩
  | walk untimed counted walk =>
    suffices ∀ {clock : U64} {count at_ : Usize} {rows last other : C}, RowsAgree rowOps rows other →
        Loop.LoopFold count (TcpEffect.HeldTextStep tcp clock) at_ rows last →
        ∃ written, Loop.LoopFold count (TcpEffect.HeldTextStep tcp clock) at_ other written ∧
          RowsAgree rowOps last written by
      obtain ⟨written, walk, same'⟩ := this same walk
      exact ⟨written, (TcpEffect.held_text_waits_effect tcp).mpr
        (.walk (s := { host with rows := other }) untimed (same.count.symm.trans counted) walk), same'⟩
    intro clock count at_ rows last other same walk
    induction walk generalizing other with
    | done past => exact ⟨other, .done past, same⟩
    | step below one inc _ ih =>
      obtain ⟨read⟩ := one
      obtain ⟨slot, left, right, readLeft, readRight, agree⟩ := same.borrow law _
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (readLeft.symm.trans read)
      obtain ⟨written, rest, same⟩ := ih (other := right (slot.map (TcpEffect.heldRow clock))) (by
        cases slot with
        | none => exact agree
        | some row => exact agree _)
      exact ⟨written, .step below (.read readRight) inc rest, same⟩

end TcpLayerSameRows
