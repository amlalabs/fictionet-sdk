import FictionetLayerTcp.Groups.output_Conn_plan_limited_transmit
import Library
import FictionetLayerTcp.Groups.output_Conn_plan_new_cold
import TcpLayer.Effect.Output.AwaitsResent

/-! # `Conn::plan_new_cold`, the one place proofs read it

`plan_new_cold` is the cold-path planner for new segments: while the text past
a gap waits for the timer's last segment (`awaitsResent`) it plans at most an
acknowledgment; otherwise it tries `plan_limited_transmit` first and emits any segment it returns; otherwise, if
`COLD_IW` is set in `cold_mask`, it delegates to `plan_new_initial`; otherwise
it delegates to `plan_new_tx` with `counted = false`.

`plan_new_cold_effect` states all outcomes as `PlanNewColdRun`. This is
the only file that unfolds `output.Conn.plan_new_cold`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `plan_new_cold` answers. -/
inductive PlanNewColdRun (self : conn.Conn B E) (unsent : U64) : output.Planned → Prop
  /-- The text past a gap waits, and an acknowledgment is owed. -/
  | awaits_ack {plan : output.Plan} (awaits : awaitsResent self = true)
      (ack_ok : output.Conn.plan_ack iR iM eR eM self = ok (some plan)) : PlanNewColdRun self unsent (.Segment plan)
  /-- The text past a gap waits, and no acknowledgment is owed. -/
  | awaits (awaits : awaitsResent self = true) (ack_none : output.Conn.plan_ack iR iM eR eM self = ok none) :
      PlanNewColdRun self unsent .Held
  /-- `plan_limited_transmit` produced a segment: emit it directly. -/
  | limited_transmit {plan : output.Plan}
      (goes : awaitsResent self = false)
      (lt_ok : output.Conn.plan_limited_transmit iR iM eR eM self unsent = ok (some plan)) :
      PlanNewColdRun self unsent (.Segment plan)
  /-- `plan_limited_transmit` planned nothing and `COLD_IW` is set: delegate to `plan_new_initial`. -/
  | initial {out : output.Planned}
      (goes : awaitsResent self = false)
      (lt_none : output.Conn.plan_limited_transmit iR iM eR eM self unsent = ok none)
      (iw_set : (self.incarnation.cold_mask &&& conn.COLD_IW) ≠ 0#u8)
      (initial_ok : output.Conn.plan_new_initial iR iM eR eM self unsent = ok out) :
      PlanNewColdRun self unsent out
  /-- `plan_limited_transmit` planned nothing and `COLD_IW` is clear: delegate to `plan_new_tx` with `counted = false`. -/
  | tx {out : output.Planned}
      (goes : awaitsResent self = false)
      (lt_none : output.Conn.plan_limited_transmit iR iM eR eM self unsent = ok none)
      (iw_clear : (self.incarnation.cold_mask &&& conn.COLD_IW) = 0#u8)
      (tx_ok : output.Conn.plan_new_tx iR iM eR eM self unsent false = ok out) :
      PlanNewColdRun self unsent out

/-- The effect lemma of `plan_new_cold`. -/
theorem plan_new_cold_effect (self : conn.Conn B E) (unsent : U64) (out : output.Planned) :
    output.Conn.plan_new_cold iR iM eR eM self unsent = ok out ↔
      PlanNewColdRun iR iM eR eM self unsent out := by
  unfold output.Conn.plan_new_cold
  rw [awaits_resent_effect, bind_ok]
  constructor
  · intro run
    cases waits : awaitsResent self with
    | true =>
      simp only [waits, ↓reduceIte] at run
      obtain ⟨_ | plan, ack, run⟩ := Library.bind_ok_inv run <;> cases Library.ok_inj run
      · exact .awaits waits ack
      · exact .awaits_ack waits ack
    | false =>
      simp only [waits, Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨_ | plan, limited, run⟩ := Library.bind_ok_inv run
      · by_cases clear : (self.incarnation.cold_mask &&& conn.COLD_IW) = 0#u8
        · simp only [lift, bind_ok, bne_eq_false_iff_eq.mpr clear, Bool.false_eq_true, ↓reduceIte] at run
          exact .tx waits limited clear run
        · simp only [lift, bind_ok, bne_iff_ne.mpr clear, ↓reduceIte] at run
          exact .initial waits limited clear run
      · cases Library.ok_inj run
        exact .limited_transmit waits limited
  · rintro (⟨waits, ack⟩ | ⟨waits, ack⟩ | ⟨waits, limited⟩ | ⟨waits, limited, set, run⟩ | ⟨waits, limited, clear, run⟩)
    · simp only [waits, ↓reduceIte, ack, bind_ok]
    · simp only [waits, ↓reduceIte, ack, bind_ok]
    · simp only [waits, Bool.false_eq_true, ↓reduceIte, limited, bind_ok]
    · simp only [waits, Bool.false_eq_true, ↓reduceIte, limited, lift, bind_ok, bne_iff_ne.mpr set, run]
    · simp only [waits, Bool.false_eq_true, ↓reduceIte, limited, lift, bind_ok, bne_eq_false_iff_eq.mpr clear, run]

end TcpEffect
