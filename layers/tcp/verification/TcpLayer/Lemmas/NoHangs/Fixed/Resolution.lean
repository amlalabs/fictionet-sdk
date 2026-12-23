import TcpLayer.Effect.Tcp.ResolutionFailure
import TcpLayer.Lemmas.NoHangs.Fixed.Frame

/-! # A wait for a next hop, and a lookup of it that failed, keep the arenas of the host -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s₁ s s' : Tcp M Bf Rn Rw Ow} {now token : U64}

theorem Fixed.of_waiting (laws : TcpStorageLaws mem) (kept : Fixed mem s₁ s)
    (run : (tcpTakes mem).LayerInst.waiting_for_v6 s token = ok s') : Fixed mem s₁ s' := by
  rcases TcpEffect.waiting_v6_effect mem run with rfl | ⟨slot, row, back, select, rfl⟩
  · exact kept
  · cases row with
    | none => exact kept.of_frame (count_none laws select) rfl (ticks_none laws select)
    | some row => exact kept.of_frame (count_some laws select _) rfl (ticks_some laws select rfl)

theorem Fixed.of_failed (laws : TcpStorageLaws mem) (kept : Fixed mem s₁ s)
    (run : (tcpTakes mem).LayerInst.failed_v6 s now token = ok s') : Fixed mem s₁ s' := by
  by_cases names : token = 0#u64
  · subst names
    exact Library.ok_inj ((TcpEffect.failed_v6_zero mem s now).symm.trans run) ▸ kept
  obtain ⟨count, counted⟩ := TcpEffect.failed_v6_count mem (now := now) names run
  obtain ⟨_, again, frame, same, -, reads⟩ := TcpEffect.failed_v6_effect mem laws.rows s now names counted
  obtain rfl := Library.ok_inj (run.symm.trans again)
  refine kept.of_frame (same.trans counted.symm) (by rw [frame]) (placeTicks_congr (same.trans counted.symm) ?_)
  intro _ _ place _
  obtain ⟨row, _, read, -⟩ := laws.rows.1 s.rows place
  refine ⟨row, _, read, (reads place).trans (by rw [read, bind_ok]), ?_⟩
  cases row with
  | none => rfl
  | some row => simp only [Option.map_some, capTicks]; split <;> rfl

end TcpLayerNoHangs
