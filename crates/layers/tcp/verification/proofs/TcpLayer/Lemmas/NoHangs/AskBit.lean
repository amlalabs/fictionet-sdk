import TcpLayer.Lemmas.NoHangs.Measure
import TcpLayer.Effect.Output.PlanAsk

/-! # What asks the peer, across a step

`askBit e row` reads the send variables, the send buffer, the probe fields, the keep-alive owed and, once a probe has
gone, the persist timer. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {Bf Rn : Type} {e : Nat} {row row' : conn.Conn Bf Rn}

/-- On a row that does not probe only the keep-alive counts. -/
theorem askBit_of_not_probing (quiet : TcpEffect.probing row = false) :
    askBit e row = if row.incarnation.send.max = row.incarnation.send.una then
      match row.incarnation.keep_alive_owed with | .Owed => 1 | .No => 0 else 0 := by
  unfold askBit; rw [quiet]; rfl

/-- With something in flight nothing is asked. -/
theorem askBit_of_flight (flight : row.incarnation.send.max ≠ row.incarnation.send.una) : askBit e row = 0 :=
  (askBit_of_not_probing (TcpEffect.probing_of_max_ne flight)).trans (ite_eq_right flight)

/-- With a probe owed neither the timers nor the wait between probes count. -/
theorem askBit_of_owed (owed : row.incarnation.retrans.probe_owed ≠ .No) :
    askBit e row = if TcpEffect.probing row then 1 else if row.incarnation.send.max = row.incarnation.send.una then
      match row.incarnation.keep_alive_owed with | .Owed => 1 | .No => 0 else 0 := by
  unfold askBit
  cases is : row.incarnation.retrans.probe_owed with
  | No => exact absurd is owed
  | _ => rfl

/-- A row whose probe is due has to ask. -/
theorem askBit_of_due {now : U64} (due : TcpEffect.probeDue row now = true) : askBit now.val row = 1 := by
  obtain ⟨probes, reached, set⟩ := TcpEffect.probeDue_iff.mp due
  simp only [askBit, probes, ↓reduceIte]
  cases row.incarnation.retrans.probe_owed with
  | No => exact ite_eq_left ⟨set, reached⟩
  | _ => rfl

/-- A row that would ask at its own clock has to ask from then on. -/
theorem askBit_of_askDue {now : U64} (due : TcpEffect.askDue row = true)
    (flat : row.incarnation.send.max = row.incarnation.send.una) (clock : row.now.val ≤ now.val) :
    askBit now.val row = 1 := by
  cases probes : TcpEffect.probing row with
  | false =>
    rw [askBit_of_not_probing probes, ite_eq_left flat, TcpEffect.keep_alive_owed_of_askDue due probes]
  | true =>
    simp only [TcpEffect.askDue, probes, ↓reduceIte] at due
    simp only [askBit, probes, ↓reduceIte]
    cases owed : row.incarnation.retrans.probe_owed with
    | No =>
      simp only [owed, Bool.and_eq_true, decide_eq_true_eq] at due
      exact ite_eq_left ⟨due.1.2, due.1.1.trans clock⟩
    | _ => rfl

/-- The persist timer counts only on a row that has sent a probe. -/
theorem askBit_persist_le {persist wake : U64}
    (sooner : TcpEffect.probing row = true → row.incarnation.retrans.probe_ms ≠ 0#u64 →
      reachedAt persist e ≤ reachedAt row.incarnation.timers.persist e) :
    askBit e { row with incarnation.timers := { row.incarnation.timers with persist, wake } } ≤ askBit e row := by
  let next : conn.Conn Bf Rn := { row with incarnation.timers := { row.incarnation.timers with persist, wake } }
  have same : TcpEffect.probing next = TcpEffect.probing row := TcpEffect.probing_frame rfl rfl
  change askBit e next ≤ askBit e row
  cases probes : TcpEffect.probing row with
  | false =>
    exact le_of_eq ((askBit_of_not_probing (same.trans probes)).trans (askBit_of_not_probing probes).symm)
  | true =>
    unfold askBit
    rw [same, probes]
    change (match row.incarnation.retrans.probe_owed with | .Owed | .Next => 1 | .No => reachedAt (TcpEffect.probeAt next) e) ≤
      match row.incarnation.retrans.probe_owed with | .Owed | .Next => 1 | .No => reachedAt (TcpEffect.probeAt row) e
    cases row.incarnation.retrans.probe_owed with
    | Owed | Next => exact le_rfl
    | No =>
      by_cases unprobed : row.incarnation.retrans.probe_ms = 0#u64
      · have at_ : TcpEffect.probeAt next = TcpEffect.probeAt row :=
          (TcpEffect.probeAt_of_unprobed (row := next) unprobed).trans (TcpEffect.probeAt_of_unprobed unprobed).symm
        exact le_of_eq (congrArg (reachedAt · e) at_)
      · have at_ : TcpEffect.probeAt next = persist := TcpEffect.probeAt_of_probed (row := next) unprobed
        rw [at_, TcpEffect.probeAt_of_probed unprobed]
        exact sooner probes unprobed

end TcpLayerNoHangs
