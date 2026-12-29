import UdpLayer.Lemmas.Sim.Bind
import UdpLayer.Top.Form.Retained

/-! # The rows after a run

There are the rows of the start and those the events made. No table holds more sockets than it has rows. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp
open UdpLayerSim Machines

set_option autoImplicit false

namespace UdpLayerTop

@[simp] theorem rowsMade_append (first next : List RetainedUdpEvent) :
    rowsMade (first ++ next) = rowsMade first + rowsMade next := List.countP_append ..

theorem slotCount_of_run {facts₀ : Udp.Host.Facts} {c₀ : Cfg} {run : List RetainedUdpEvent} {q : RunWithConfig}
    (runs : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) run q) :
    (cfgWithLive c₀ q.live).slotCount = c₀.slotCount + rowsMade run := by
  induction runs with
  | nil start => rw [start.2]; rfl
  | @snoc _ _ _ event _ step ih =>
    rw [rowsMade_append, ← Nat.add_assoc, ← ih]
    cases event with
    | configured event =>
      cases event with
      | pull event =>
        cases event with
        | base => rw [step.1]; rfl
        | reportPull => cases step; rfl
      | configure => obtain ⟨slots, rfl⟩ := step; exact slots
      | grow => cases step; rfl
    | refresh => obtain ⟨slots, rfl⟩ := step; exact slots
    | retainedSend | retainedRefuse => rw [step.1]; rfl

theorem slotCount_le_count {R T : Type} {rows : layer.Rows R T} {t : R} {n : Usize} (count : rows.count t = ok n) :
    Udp.Host.udpSlotCount rows t ≤ n.val := by
  rw [udpSlotCount_eq rows t n count]
  exact (List.length_filter_le ..).trans_eq List.length_range

end UdpLayerTop
