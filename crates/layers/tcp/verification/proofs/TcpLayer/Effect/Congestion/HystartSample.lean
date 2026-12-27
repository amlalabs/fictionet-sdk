import FictionetLayerTcp
import TcpLayer.Effect.Congestion.HyStartConstants
import TcpLayer.Effect.Congestion.HystartOn
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64

/-! # `congestion::hystart_sample`, the one place proofs read it

HyStart++ on an RTT sample of `rtt` ms (RFC 9406 section 4.2, `hySampled`):
while HyStart++ runs, the round's minimum RTT and the sample count, then,
from `N_RTT_SAMPLE` samples on, the exit from slow start to CSS on a delay
increase and the return to slow start when the RTT falls below the CSS
baseline. `hystart_sample_eq` is the only proof that unfolds
`congestion.hystart_sample`; `hySampled_frame` says only the HyStart++ state
changes.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.Congestion

/-- `RttThresh` for a last round's minimum of `last` ms:
`max(MIN_RTT_THRESH, min(last / MIN_RTT_DIVISOR, MAX_RTT_THRESH))`. -/
def rttThresh (last : U64) : U64 :=
  TcpEffect.greater congestion.MIN_RTT_THRESH
    (TcpEffect.lesser (UScalar.ofNatCore (last.val / 8) (by
      have := last.hBounds
      simp at *
      omega)) congestion.MAX_RTT_THRESH)

/-- The HyStart++ state after the sample `rtt`, given HyStart++ runs. -/
def sampledState (h : congestion.HyStart) (rtt : U64) : congestion.HyStart :=
  let current := TcpEffect.lesser h.current_round_min_rtt rtt
  let count := core.num.U64.saturating_add h.rtt_sample_count 1#u64
  let w := { h with current_round_min_rtt := current, rtt_sample_count := count }
  if count < congestion.N_RTT_SAMPLE then w
  else if h.css_baseline_min_rtt = congestion.NO_RTT then
    if (current = congestion.NO_RTT) || (h.last_round_min_rtt = congestion.NO_RTT) then w
    else if current ≥ core.num.U64.saturating_add h.last_round_min_rtt
        (rttThresh h.last_round_min_rtt) then
      { w with css_baseline_min_rtt := current, css_rounds := 1#u64 }
    else w
  else if current < h.css_baseline_min_rtt then
    { w with css_baseline_min_rtt := congestion.NO_RTT, css_rounds := 0#u64 }
  else w

/-- What `hystart_sample` answers. -/
def hySampled (c : congestion.Congestion) (rtt : U64) : congestion.Congestion :=
  if hyStartOn c then { c with hystart := sampledState c.hystart rtt } else c

/-- The effect lemma of `congestion::hystart_sample`. -/
theorem hystart_sample_eq (c : congestion.Congestion) (rtt : U64) :
    congestion.hystart_sample c rtt = ok (hySampled c rtt) := by
  unfold congestion.hystart_sample hySampled sampledState rttThresh
  rw [hystart_on_eq, bind_ok]
  by_cases on : hyStartOn c = true
  · simp only [on, ↓reduceIte]
    rw [TcpEffect.min64_eq, bind_ok]
    simp only [lift, bind_ok]
    split
    · rfl
    · split
      · split
        · rfl
        · obtain ⟨q, hq, hqv⟩ := UScalar.div_spec c.hystart.last_round_min_rtt
            (y := congestion.MIN_RTT_DIVISOR) (by rw [congestion.MIN_RTT_DIVISOR_val]; decide)
          have hqEq : q = UScalar.ofNatCore (c.hystart.last_round_min_rtt.val / 8) (by
              have := c.hystart.last_round_min_rtt.hBounds
              simp at *
              omega) :=
            UScalar.eq_of_val_eq (by rw [hqv, congestion.MIN_RTT_DIVISOR_val]; rfl)
          rw [hq, bind_ok, hqEq, TcpEffect.min64_eq, bind_ok, TcpEffect.max64_eq, bind_ok]
          split <;> rfl
      · split <;> rfl
  · have off : hyStartOn c = false := by simpa using on
    simp [off]

/-- Only the HyStart++ state changes. -/
theorem hySampled_frame (c : congestion.Congestion) (rtt : U64) :
    hySampled c rtt = { c with hystart := (hySampled c rtt).hystart } := by
  unfold hySampled; split <;> rfl

end TcpEffect.Congestion
