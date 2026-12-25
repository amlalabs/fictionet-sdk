import LinkLayer.Top.Form.Rule
import LinkLayer.Top.Mtu.Ipv6Up

/-! # A packet Link hands IP came in a frame

By Link's rules with their settings (`linkConfigRfc`): the events a log goes on with hand IP a packet
only if a frame came in them (`packet_of_frame`). Link keeps no packet back: what it queues for IP are
notices (`LinkMtu.step_keeps`), and an event that hands a packet up at once has taken its frame. -/

open Machines
open _root_.Link.Calls

set_option autoImplicit false

namespace LinkLayerForm

/-- Link hands IP a packet. -/
def isIp : Up → Bool
  | .ip _ => true
  | _ => false

/-- The device handed Link a frame. -/
def isFrame : Below → Bool
  | .frame _ => true
  | _ => false

/-- One event: with nothing but notices owed IP before it, it hands up a packet only out of a frame it took. -/
theorem step_packets {c named : Config} {q q' : State} {e : Ev} (step : Step c q e q')
    (owed : ∀ u ∈ q.nd.owedUp, LinkMtu.Notice u) :
    ((rfc named).up e).countP isIp ≤ ((rfc named).below e).countP isFrame := by
  cases e with
  | station e =>
    cases e with
    | ip _ _ out => cases out <;> simp [rfc, Rfc.ofSteps, isIp, isFrame]
    | _ => simp [rfc, Rfc.ofSteps]
  | bareIpIn _ out => cases out <;> simp [rfc, Rfc.ofSteps, isIp, isFrame]
  | up u =>
    obtain ⟨_, _, was, -⟩ := step
    have notice := owed u (by rw [was]; simp)
    cases u with
    | ip packet => exact (notice packet rfl).elim
    | _ => simp [rfc, Rfc.ofSteps, isIp]
  | _ => simp [rfc, Rfc.ofSteps, isIp]

/-- Every state of the rules with their settings owes IP notices only. -/
theorem runs_owe_notices {c₀ : Config} {log : List LinkConfigEv} {cs : LinkConfigState}
    (runs : Rfc.Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) log cs) :
    ∀ u ∈ cs.state.nd.owedUp, LinkMtu.Notice u := by
  induction runs with
  | nil first => subst first; exact fun _ mem => nomatch mem
  | @snoc _ _ _ e _ step ih =>
    cases e with
    | normal | directAddress4 | directRequest6 =>
      exact fun u mem => ((LinkMtu.step_keeps step.1).owed u mem).elim (ih u) id
    | directSetIpv4Broadcasts | directSetAddress => rw [step]; exact ih
    | directLearn4 => rw [step.2]; exact ih

/-- **The packets handed up came in frames**, one each, among the events `more` a log goes on with. -/
theorem packets_le_frames {c₀ : Config} {log more : List LinkConfigEv}
    (allowed : (linkConfigRfc c₀).Allowed (log ++ more)) :
    (more.flatMap (linkConfigRfc c₀).up).countP isIp ≤ (more.flatMap (linkConfigRfc c₀).below).countP isFrame := by
  obtain ⟨_, runs⟩ := allowed
  rw [List.countP_flatMap, List.countP_flatMap]
  refine List.sum_le_sum fun e inside => ?_
  obtain ⟨_, _, _, before, step⟩ := LinkMtu.runs_mem runs (List.mem_append_right log inside)
  cases e with
  | normal => exact step_packets (named := c₀) step.1 (runs_owe_notices before)
  | _ => exact Nat.zero_le _

end LinkLayerForm
