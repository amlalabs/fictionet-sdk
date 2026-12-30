import TcpLayer.Effect.Tcp.ResolutionFailure
import TcpLayer.Lemmas.NoHangs.Fixed.HostKept

/-! # A wait for a next hop, and a lookup of it that failed, keep the arenas of the host -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerSackInv (tablePlaces_of_read)

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {scope : Scope} {s₁ s s' : Tcp M Bf Rn Rw Ow} {now : U64} {hop : U128}

theorem HostKept.of_waiting (laws : TcpStorageLaws mem) (kept : HostKept mem scope s₁ s)
    (run : (tcpTakes mem).LayerInst.waiting_for_v6 s hop = ok s') : HostKept mem scope s₁ s' := by
  rcases TcpEffect.waiting_v6_effect mem run with rfl | ⟨slot, row, back, select, rfl⟩
  · exact kept
  · cases row with
    | none => exact kept.of_frame (.none laws select)
    | some row => exact kept.of_frame (.some laws select (.same rfl rfl rfl))

theorem HostKept.of_failed (laws : TcpStorageLaws mem) (kept : HostKept mem scope s₁ s)
    (run : (tcpTakes mem).LayerInst.failed_v6 s now hop = ok s') : HostKept mem scope s₁ s' := by
  by_cases names : hop = 0#u128
  · subst names
    exact Library.ok_inj ((TcpEffect.failed_v6_zero mem s now).symm.trans run) ▸ kept
  obtain ⟨count, counted⟩ := TcpEffect.failed_v6_count mem (now := now) names run
  obtain ⟨_, again, frame, same, -, reads⟩ := TcpEffect.failed_v6_effect mem laws.rows s now names counted
  obtain rfl := Library.ok_inj (run.symm.trans again)
  have counts := same.trans counted.symm
  refine kept.of_frame ⟨counts, placeTicks_congr counts fun _ _ place _ => ?_, funext fun place => ?_, fun i row' read => ?_⟩
    (by rw [frame]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, le_rfl⟩)
  · obtain ⟨row, _, read, -⟩ := laws.rows.1 s.rows place
    refine ⟨row, _, read, (reads place).trans (by rw [read, bind_ok]), ?_⟩
    cases row with
    | none => rfl
    | some row => simp only [Option.map_some, capTicks]; split <;> rfl
  · obtain ⟨row, _, read, -⟩ := laws.rows.1 s.rows place
    rw [tablePlaces_of_read ((reads place).trans (by rw [read, bind_ok])), tablePlaces_of_read read]
    cases row with
    | none => rfl
    | some row => simp only [Option.map_some]; split <;> rfl
  · obtain ⟨row, _, before, -⟩ := laws.rows.1 s.rows i
    have read := (reads i).symm.trans read
    rw [before, bind_ok] at read
    cases row with
    | none => cases Library.ok_inj read
    | some row =>
      obtain rfl := Option.some.inj (Library.ok_inj read)
      exact ⟨row, before, by dsimp only; split <;> exact ⟨.same rfl rfl, .same rfl, .same rfl⟩⟩

end TcpLayerNoHangs
