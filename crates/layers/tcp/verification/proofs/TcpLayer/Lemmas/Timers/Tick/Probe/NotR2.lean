import TcpLayer.Effect.Alive.IdleDue
import TcpLayer.Inv.TopInv.RowDefs.WindowProbeExpired

/-! # Below the row's R2 the log's R2 is not reached, with the window closed -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerRetransmitTimeout (since r2Due r2Limit zeroWindow)

set_option autoImplicit false

namespace TcpLayerTopTimersTickProbe

variable {Bf Rn M : Type}

/-- Below the row's R2 the log's R2 is not reached at a timeout that counts. -/
theorem notR2_of_row {row : conn.Conn Bf Rn} {a : Agreed} {tr : List (Entry M)} {now : U64} {expiry : Entry M}
    (is : Expiry a tr now.val expiry) (stall : ProbeStall row a tr) (closed : zeroWindow row = true)
    (idle : row.send.max = row.send.una)
    (setting : r2AboveR1 tcpEndpointConfig.r1 (r2Now tcpEndpointConfig tr) =
      if row.settings.r2_ms = seq.FAR then none
      else some (.timeoutsAndElapsed 4 row.settings.r2_ms.val))
    (below : ∃ el, seq.sub0 now (since row) = ok el ∧ r2Due row el = false) :
    ∀ r2, (windowThresholds tcpEndpointConfig tr).2 = some r2 →
      windowProbesReached a (tr ++ [expiry]) now.val r2 = true → windowProbesAnswered a tr = true := by
  intro r2 at_ reached
  exfalso
  obtain ⟨el, elapsed, below⟩ := below
  change r2AboveR1 tcpEndpointConfig.r1 (r2Now tcpEndpointConfig tr) = some r2 at at_
  rw [setting] at at_
  split at at_
  · cases at_
  rename_i finite
  obtain rfl := Option.some.inj at_
  simp only [windowProbesReached, windowProbes_expiry a tr is, Bool.and_eq_true, decide_eq_true_eq] at reached
  obtain ⟨four, late⟩ := reached
  have since_ := stall.since closed
  have counts := (stall.counted closed idle).1
  by_cases set_ : since row = seq.FAR
  · rw [ite_eq_left set_] at since_
    simp [since_] at late
  rw [ite_eq_right set_] at since_
  simp only [since_, Option.isSome_some, ↓reduceIte, Option.any_some, decide_eq_true_eq] at four late counts
  have sinceFinite : (since row).val < seq.FAR.val := by
    have : (since row).val ≠ seq.FAR.val := fun same => set_ (UScalar.eq_of_val_eq same)
    have far := seq.FAR_val
    scalar_tac
  have r1v : conn.R1_RETRANSMISSIONS.val = 3 := conn.R1_RETRANSMISSIONS_val
  have limit : r2Limit row = row.settings.r2_ms := by
    unfold r2Limit
    rw [ite_eq_right fun same => by simp [zeroWindow, same] at closed]
  have limitFinite : row.settings.r2_ms.val < seq.FAR.val := by
    have ne : row.settings.r2_ms.val ≠ seq.FAR.val := fun same => finite (UScalar.eq_of_val_eq same)
    have far := seq.FAR_val
    scalar_tac
  have elv := TcpEffect.sub0_val elapsed
  have due : r2Due row el = true := by
    unfold r2Due
    simp only [limit, Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, ge_iff_le,
      UScalar.lt_equiv, UScalar.le_equiv, r1v, probeAnswered_of_idle idle]
    refine ⟨⟨⟨⟨sinceFinite, ?_⟩, limitFinite⟩, ?_⟩, by simp⟩ <;> omega
  rw [below] at due
  cases due

/-- A row's timeout of the probes' timer below R2 leaves the log below R2 when it counts there. -/
theorem notR2_of_probe {row : conn.Conn Bf Rn} {a : Agreed} {tr : List (Entry M)} {now : U64}
    (stall : ProbeStall row a tr) (timer : ProbeTimer row a tr) (closed : zeroWindow row = true)
    (idle : row.send.max = row.send.una)
    (setting : r2AboveR1 tcpEndpointConfig.r1 (r2Now tcpEndpointConfig tr) =
      if row.settings.r2_ms = seq.FAR then none
      else some (.timeoutsAndElapsed 4 row.settings.r2_ms.val))
    (below : row.retrans.first_handoff = .None → ∃ el, seq.sub0 now (since row) = ok el ∧ r2Due row el = false)
    (counts : probePutOff a tr = false) :
    ∀ r2, (windowThresholds tcpEndpointConfig tr).2 = some r2 →
      windowProbesReached a (tr ++ [.probeExpired now.val]) now.val r2 = true → windowProbesAnswered a tr = true := by
  cases handoff : row.retrans.first_handoff with
  | None => exact notR2_of_row (.inl ⟨rfl, counts⟩) stall closed idle setting (below handoff)
  | Deferred =>
    intro r2 at_ reached
    change r2AboveR1 tcpEndpointConfig.r1 (r2Now tcpEndpointConfig tr) = some r2 at at_
    rw [setting] at at_
    split at at_ <;> cases at_
    simp [windowProbesReached, windowProbes_expiry a tr (.inl ⟨rfl, counts⟩), timer.put_off handoff counts] at reached

end TcpLayerTopTimersTickProbe
