import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.LayerUnsent
import TcpLayer.Effect.Tcp.LayerDeferred
import TcpLayer.Effect.Tcp.UnsentChosen
import TcpLayer.Effect.Tcp.DeferredChosen
import TcpLayer.Effect.Tcp.TakeOwed

/-! # The clock after `unsent` and `deferred`

`unsent_clock`, `deferred_clock`: `Tcp::unsent_chosen` and
`Tcp::deferred_chosen` start with `step_clock(now)` and write the clock
nowhere else (`take_owed`, which `deferred` runs at the clock's ceiling,
keeps it), so they leave the clock at `max clock now` (`now` read by
`seq::clock_at`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines
open TcpLayerTopInv
open TcpLayerStepClock (stepped effNow effNow_val stepped_clock)

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- `take_owed` keeps the clock. -/
theorem take_owed_clock {s s' : Tcp M Bf Rn Rw Ow} {o : Owed}
    (h : Tcp.take_owed mem s = ok (o, s')) : s'.clock = s.clock := by
  rw [TcpEffect.Tcp.take_owed_eq] at h
  obtain ⟨_, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
  obtain ⟨_, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
  split at h <;> (rw [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; rfl)

/-- `unsent` leaves the clock at `max clock now`. -/
theorem unsent_clock {s s' : Tcp M Bf Rn Rw Ow} {now : U64} {f : Nr}
    (e : (tcpTakes mem).LayerInst.unsent s now f = ok s') :
    s'.clock.val = max (callTime now) s.clock.val := by
  have e' := (TcpEffect.Tcp.layer_unsent_eq mem s now f).symm.trans e
  rw [TcpEffect.Tcp.unsent_chosen_eq, TcpLayerStepClock.step_clock_eq, bind_ok] at e'
  rw [← effNow_val, ← stepped_clock]
  generalize stepped s now = s1 at e'
  generalize effNow s now = now1 at e'
  simp only [Aeneas.Std.uncurry_apply_pair] at e'
  split at e'
  · rw [ok.injEq] at e'; subst e'; rfl
  · obtain ⟨⟨_, s2⟩, h2, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    simp only [Aeneas.Std.uncurry_apply_pair] at e'
    rw [ok.injEq] at e'; subst e'
    have hc := take_owed_clock mem h2
    show s2.clock.val = _
    rw [hc]
  · obtain ⟨_, -, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    obtain ⟨_, -, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    obtain ⟨_, -, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    obtain ⟨_, -, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    split at e' <;> (rw [ok.injEq] at e'; subst e'; rfl)

/-- `deferred` leaves the clock at `max clock now`. -/
theorem deferred_clock {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    (e : (tcpTakes mem).LayerInst.deferred s now = ok s') :
    s'.clock.val = max (callTime now) s.clock.val := by
  have e' := (TcpEffect.Tcp.layer_deferred_eq mem s now).symm.trans e
  rw [TcpEffect.Tcp.deferred_chosen_eq, TcpLayerStepClock.step_clock_eq, bind_ok] at e'
  rw [← effNow_val, ← stepped_clock]
  generalize stepped s now = s1 at e'
  generalize effNow s now = now1 at e'
  simp only [Aeneas.Std.uncurry_apply_pair] at e'
  split at e'
  · rw [ok.injEq] at e'; subst e'; rfl
  · obtain ⟨_, -, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    split at e'
    · obtain ⟨_, -, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
      rw [ok.injEq] at e'; subst e'; rfl
    · -- At the clock's ceiling the head reply is dropped (#442).
      obtain ⟨⟨_, s2⟩, h2, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
      simp only [Aeneas.Std.uncurry_apply_pair] at e'
      rw [ok.injEq] at e'; subst e'
      have hc := take_owed_clock mem h2
      show s2.clock.val = _
      rw [hc]
  · obtain ⟨_, -, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    obtain ⟨_, -, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    obtain ⟨_, -, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    obtain ⟨_, -, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    obtain ⟨_, -, e'⟩ := TcpLayerScoreboard.bind_ok_inv e'
    split at e' <;> (rw [ok.injEq] at e'; subst e'; rfl)

#print axioms take_owed_clock
#print axioms unsent_clock
#print axioms deferred_clock

end TcpLayerNoHangs
