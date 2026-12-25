import TcpLayer.Effect.Alive.PutOff
import TcpLayer.Inv.TopInv.HoldLater
import TcpLayer.Inv.TopInv.RowDefs.WindowWaits
import TcpLayer.Lemmas.Timers.Chosen
import TcpLayer.Lemmas.Timers.Waited

/-! # What waits for the window when the layer below puts a row off

A row that is put off has its mark, so it is asked for again. When the segment put off is the first one, its text
counts from now on: the persist timer had not run out, so that is no later than the override timeout after the text
began to wait. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopTimersChosen

variable {M B E : Type} {row armed : conn.Conn B E} {plan : output.Plan} {now : U64}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

theorem deferRow_windowWaits {a : Agreed} {log : List (Entry M)}
    (arm : output.Conn.arm_deferred_first iR iM eR eM row plan now = ok armed) (later : row.now.val ≤ now.val)
    (waits : WindowWaits row a log) : WindowWaits (deferRow armed) a log := by
  have marked : RowReadyOrDeferred (deferRow armed) := .inr (TcpEffect.cold_mark armed.cold_mask)
  have same (kept : armed = row) : WindowWaits (deferRow armed) a log := by
    subst kept
    exact waits.of_frame (fun _ => marked) (persist :=
      (PersistWaited.of_waited armed).elim (fun kept => (congrArg UScalar.val kept).le) (·.1.le))
  by_cases before : row.retrans.first_handoff = .Deferred
  · have never : canArmDeferredFirst row plan = false := by
      simp only [conn.Conn.retrans] at before
      simp [canArmDeferredFirst, before]
    rw [arm_deferred_first_spec, never, ite_eq_right Bool.false_ne_true] at arm
    exact same (Library.ok_inj arm).symm
  obtain ⟨_, run, shape⟩ := arm_deferred_first_fields iR iM eR eM row plan now
  obtain rfl := Library.ok_inj (run.symm.trans arm)
  rcases shape with kept | ⟨_, stopped, deadline, _, rfl, ends, _⟩
  · exact same kept
  refine ⟨waits.shut, fun _ => .inl marked, fun k x m stood at_ => ?_⟩
  have persist : (deferRow _).timers.persist = TcpEffect.armDeferredPersist row now :=
    congrArg conn.Timers.persist (TcpEffect.waitTimers_deferred rfl)
  rcases waits.text k x m stood at_ with due | held | put_off
  · unfold TcpEffect.armDeferredPersist at persist
    split at persist
    · exact .inl (persist ▸ due)
    · have := le_far row.timers.persist
      by_cases far : row.timers.persist = seq.FAR
      · exact .inl (by rw [persist, ← far]; exact due)
      · refine .inr (.inr ⟨rfl, ?_, .inl marked⟩)
        have : row.timers.persist.val ≠ seq.FAR.val := fun e => far (UScalar.eq_of_val_eq e)
        change now.val ≤ _
        simp only [conn.Conn.timers] at *
        omega
  · refine .inr (.inl ⟨held.1, (le_far _).trans ?_⟩)
    rw [ite_eq_left held.1, stopped] at ends
    exact ends.ge
  · exact absurd put_off.1 before

end TcpLayerTopTimersChosen
