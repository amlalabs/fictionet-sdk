import TcpLayer.Lemmas.Late.ProbesSent

/-! # When what waits behind a closed window goes

The first window probe goes within the timeout after the window closed, and each later one by the time that
`spacedProbe` gives (`probe_due`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerRtoWhole

set_option autoImplicit false

namespace TcpLayerLate

variable {Bf Rn M : Type} {row : conn.Conn Bf Rn} {a a₀ : Agreed} {log log₀ : List (Entry M)} {p : RtoProfile} {clock since : Nat}

/-- The row's clause may be of another reading `log₀` that shows the same probes. -/
theorem probe_due (timed : ProbesTimed row a₀ log₀) (probes : probesSince a₀ log₀ = probesSince a log)
    (asked : ∃ older, probesOf a log = probesSince a log ++ older ∧ ∀ t ∈ older, t ≤ row.retrans.una_since.val)
    (closed : row.retrans.una_since.val ≤ since) (started : row.retrans.una_since.val ≤ clock)
    (times : EntryTimesOk log) (by_clock : ∀ e ∈ log, e.time ≤ clock) (early : clock < U64.max / 2)
    (cap : p.cap = some 60000) (longest : row.rtt.rto.val ≤ 60000) (most : (row.rtt.rto.val : Rat) ≤ wholeRto p a log) :
    ∃ due, ClosedDue row due ∧ due ≤ clock + 60000 ∧
      ((due : Rat) ≤ since + wholeRto p a log ∨ (due : Rat) ≤ spacedProbe p a log) := by
  have rto : (TcpEffect.rtoMs row).val = row.rtt.rto.val := TcpEffect.rtoMs_val_of_bounded row longest
  by_cases unprobed : row.retrans.probe_ms = 0#u64
  · refine ⟨_, (timed.first unprobed).due, by omega, .inl ?_⟩
    have closed : (row.retrans.una_since.val : Rat) ≤ since := by exact_mod_cast closed
    rw [rto]
    push_cast
    linarith
  · obtain ⟨last, earlier, went, next⟩ := timed.next unprobed
    obtain ⟨older, all, before_⟩ := asked
    rw [probes] at went
    obtain ⟨e, inside, rfl⟩ := probe_in_log (t := last) (by rw [all, went]; exact List.mem_cons_self)
    have came := by_clock e inside
    have capped := next.capped
    refine ⟨_, next.due, by omega, .inr (interval_le times went all before_ cap capped ?_)⟩
    have spaced := next.spaced (by rw [seq.FAR_val]; have := U64.max_eq; omega)
    cases earlier with
    | nil => exact ⟨le_trans (by exact_mod_cast rto ▸ spaced.1) most, spaced.2⟩
    | cons => exact spaced

end TcpLayerLate
