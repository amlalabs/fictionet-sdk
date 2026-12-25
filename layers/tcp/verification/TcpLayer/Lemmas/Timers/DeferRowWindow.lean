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

private theorem marked (c : conn.Conn B E) : RowReadyOrDeferred (deferRow c) := .inr (TcpEffect.cold_mark c.cold_mask)

private theorem persist_le (c : conn.Conn B E) : (deferRow c).timers.persist.val ≤ c.timers.persist.val :=
  (PersistWaited.of_waited c).elim (fun kept => (congrArg UScalar.val kept).le) (·.1.le)

/-- The text of a row that is put off waits from the time it waited from. -/
theorem deferRow_textWaitsFrom {since : Nat}
    (arm : output.Conn.arm_deferred_first iR iM eR eM row plan now = ok armed) (later : row.now.val ≤ now.val)
    (from_ : TextWaitsFrom row since) : TextWaitsFrom (deferRow armed) since := by
  have same (kept : armed = row) : TextWaitsFrom (deferRow armed) since := by
    subst kept
    exact from_.of_frame (fun _ => marked _) (persist := persist_le _)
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
  have persist {c : conn.Conn B E} (first : c.retrans.first_handoff = .Deferred) :
      (deferRow c).timers.persist = c.timers.persist :=
    show (TcpEffect.waitTimers c).persist = _ from
      congrArg conn.Timers.persist (TcpEffect.waitTimers_deferred first)
  unfold TextWaitsFrom PersistHeld
  rw [persist rfl]
  change (TcpEffect.armDeferredPersist row now).val ≤ max row.now.val _ ∨
    (_ ∧ (TcpEffect.armDeferredPersist row now).val ≤ deadline.val) ∨ _
  rcases from_ with due | held | put_off
  · unfold TcpEffect.armDeferredPersist
    split
    · exact .inl due
    · rename_i running
      have most := le_far row.timers.persist
      by_cases far : row.timers.persist.val = seq.FAR.val
      · exact .inl (far ▸ due)
      · refine .inr (.inr ⟨rfl, ?_, .inl (marked _)⟩)
        change now.val ≤ _
        change row.timers.persist.val ≤ max row.now.val _ at due
        change ¬ (row.timers.persist.val ≤ _ ∧ row.timers.persist.val < _) at running
        omega
  · refine .inr (.inl ⟨held.1, (le_far _).trans ?_⟩)
    rw [ite_eq_left held.1, stopped] at ends
    exact ends.ge
  · exact absurd put_off.1 before

theorem deferRow_windowWaits {a : Agreed} {log : List (Entry M)}
    (arm : output.Conn.arm_deferred_first iR iM eR eM row plan now = ok armed) (later : row.now.val ≤ now.val)
    (prepared : now.val ≤ row.now.val)
    (window : row.state ≠ .TimeWait → RestedWith false a log → row.send.window ≠ 0#u64)
    (waits : WindowWaits row a log) : WindowWaits (deferRow armed) a log := by
  obtain ⟨next, run, shape⟩ := arm_deferred_first_fields iR iM eR eM row plan now
  obtain rfl := Library.ok_inj (run.symm.trans arm)
  have text := fun k x m stood at_ => deferRow_textWaitsFrom arm later (waits.text k x m stood at_)
  rcases shape with rfl | ⟨_, _, _, _, rfl, _⟩
  · refine waits.of_frame (fun _ => marked _) (persist := ?_)
    rcases TcpEffect.waitTimers_cases next with same | ⟨-, -, -, moved⟩
    · exact .inl (show (TcpEffect.waitTimers next).persist = _ from congrArg conn.Timers.persist same)
    · refine .inr ⟨persist_le _, fun live rested => .inl ?_⟩
      change (TcpEffect.waitTimers next).persist.val ≤ _
      rw [moved]
      exact (TcpEffect.persistFrom_open (window live rested) _).trans (le_max_right _ _)
  · exact ⟨waits.since, waits.counted, fun _ => .inl (marked _), text, fun _ _ _ => prepared,
      fun _ _ put => .of_ready (marked _) put prepared, fun _ _ => nofun⟩

end TcpLayerTopTimersChosen
