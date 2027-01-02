import TcpLayer.Effect.Tcp.ChooseRowsCold
import TcpLayer.Lemmas.Timers.ColdWalk.Keeps
import TcpLayer.Lemmas.Timers.ColdWalk.OfferFrame

/-! # A run of `Tcp::choose_rows_cold` as its walk -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerColdWalk

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s s' : Tcp M Bf Rn Rw Ow}
  {eff : U64} {reply : Bool} {row : Option (Usize × Usize)}

/-- The walk starts at a row of the table when it has one. -/
theorem of_run {count : Usize}
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (run : Tcp.choose_rows_cold mem s eff reply = ok (row, s')) :
    ∃ first, (0 < count.val → first.val < count.val) ∧
      Tcp.choose_rows_cold_loop mem s eff reply count first 0#usize = ok (row, s') := by
  rw [TcpEffect.Tcp.choose_rows_cold_eq, counted, bind_ok] at run
  split at run <;> rw [bind_ok] at run
  · rename_i inside
    exact ⟨_, fun _ => inside, run⟩
  · exact ⟨0#usize, id, run⟩

/-- The walk moves the clock at most to `eff`, keeps the deferrals and drops no reply. -/
theorem frame_of_run (run : Tcp.choose_rows_cold mem s eff reply = ok (row, s')) :
    OfferFrame eff s s' := by
  obtain ⟨count, counted, -⟩ := Library.bind_ok_inv run
  obtain ⟨first, -, walk⟩ := of_run counted run
  exact (keeps mem (OfferFrame eff s) eff reply count
    (fun t at_ o t' kept offered => kept.trans (offer_frame mem t at_ _ o t' offered))
    (fun _ kept => kept.nothing) count.val s s' first 0#usize row (by simp)
    (OfferFrame.refl _ _) walk).1

end TcpLayerColdWalk
