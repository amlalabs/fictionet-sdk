import FictionetLayerTcp
import Library
import TcpLayer.Effect.Congestion.New

/-! # `Congestion::opened`, the one place proofs read it

`Congestion::opened` starts from `Congestion::new mss` and sets `recover` to
`iss` and `repair` to `repair`.

`opened_effect` states a run from `Congestion::new`. It is the only proof that
unfolds `congestion.Congestion.opened`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.Congestion

/-- The effect lemma of `Congestion::opened`, the only proof that unfolds it. -/
theorem opened_effect (mss iss : U64) (repair : congestion.Repair) (out : congestion.Congestion) :
    congestion.Congestion.opened mss iss repair = ok out ↔
      ∃ base, congestion.Congestion.new mss = ok base ∧
        out = { base with recover := iss, repair := repair } := by
  unfold congestion.Congestion.opened
  constructor
  · intro h
    obtain ⟨base, hbase, hok⟩ := Library.bind_ok_inv h
    exact ⟨base, hbase, (Library.ok_inj hok).symm⟩
  · rintro ⟨base, hbase, rfl⟩
    rw [hbase, bind_ok]

/-- `Congestion::opened` when `Congestion::new mss` is known. -/
theorem opened_of_new {mss iss : U64} {repair : congestion.Repair} {base : congestion.Congestion}
    (hbase : congestion.Congestion.new mss = ok base) :
    congestion.Congestion.opened mss iss repair =
      ok { base with recover := iss, repair := repair } :=
  (opened_effect mss iss repair _).mpr ⟨base, hbase, rfl⟩

/-- A run of `Congestion::opened`, read down to the `initial_window` call. -/
theorem opened_state {mss iss : U64} {repair : congestion.Repair} {cg : congestion.Congestion}
    (h : congestion.Congestion.opened mss iss repair = ok cg) :
    ∃ iw, congestion.initial_window mss = ok iw ∧
      cg = { newState mss iw with recover := iss, repair := repair } := by
  obtain ⟨base, hbase, rfl⟩ := (opened_effect _ _ _ _).mp h
  obtain ⟨iw, hiw, rfl⟩ := (new_effect _ _).mp hbase
  exact ⟨iw, hiw, rfl⟩

end TcpEffect.Congestion
