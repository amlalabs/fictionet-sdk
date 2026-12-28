import FictionetLayerTcp.Groups.output_Conn_probe_at
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Effect.Output.Probing
import TcpLayer.Effect.Seq.Reached

/-! # `Conn::probe_at`, the one place proofs read it

When the next probe of a closed window is due: the first one a retransmission timeout after the window
closed (RFC 9293 section 3.8.6.1, SHLD-29), whatever the persist timer runs for until then, and from then
on when that timer runs out (`probeAt`). `probeDue` says that a row owes one now, and `probeTimed` is the row whose
persist timer runs to that time. `probe_at_eq` is the only proof that unfolds `output.Conn.probe_at`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- When the next probe of the closed window is due. -/
def probeAt (row : conn.Conn B E) : U64 :=
  if row.incarnation.retrans.probe_ms = 0#u64 then
    core.num.U64.saturating_add row.incarnation.retrans.una_since (rtoMs row)
  else row.incarnation.timers.persist

/-- The effect lemma of `probe_at`, the only proof that unfolds it. -/
theorem probe_at_eq (row : conn.Conn B E) : output.Conn.probe_at iR iM eR eM row = ok (probeAt row) := by
  simp only [output.Conn.probe_at, rto_ms_eq, bind_ok, probeAt]
  split <;> rfl

/-- The first probe is due one RTO after the window closed. -/
theorem probeAt_of_unprobed {row : conn.Conn B E} (unprobed : row.incarnation.retrans.probe_ms = 0#u64) :
    probeAt row = core.num.U64.saturating_add row.incarnation.retrans.una_since (rtoMs row) :=
  ite_eq_left unprobed

theorem rtoMs_congr {row row' : conn.Conn B E} (rtt : row'.incarnation.rtt = row.incarnation.rtt) :
    rtoMs row' = rtoMs row := by
  simp only [rtoMs, rtt]

/-- `probeAt` reads the wait between probes, the time the window closed, the RTO and the persist timer. -/
theorem probeAt_congr {row row' : conn.Conn B E}
    (ms : row'.incarnation.retrans.probe_ms = row.incarnation.retrans.probe_ms)
    (since : row'.incarnation.retrans.una_since = row.incarnation.retrans.una_since) (rto : rtoMs row' = rtoMs row)
    (persist : row'.incarnation.timers.persist = row.incarnation.timers.persist) : probeAt row' = probeAt row := by
  simp only [probeAt, ms, since, rto, persist]

/-- The first probe is due after the window closed. -/
theorem probeAt_after {row : conn.Conn B E} (unprobed : row.incarnation.retrans.probe_ms = 0#u64)
    (rto : 1 ≤ row.incarnation.rtt.rto.val) :
    min (row.incarnation.retrans.una_since.val + 1) seq.FAR.val ≤ (probeAt row).val := by
  rw [probeAt_of_unprobed unprobed, Library.u64_saturating_add_val, ← seq.FAR_val_max]
  have := rtoMs_val row
  omega

/-- After a probe the next one is due as the persist timer runs out. -/
theorem probeAt_of_probed {row : conn.Conn B E} (probed : row.incarnation.retrans.probe_ms ≠ 0#u64) :
    probeAt row = row.incarnation.timers.persist :=
  ite_eq_right probed

/-- The row with its persist timer set to the time of the next probe. -/
abbrev probeTimed (row : conn.Conn B E) : conn.Conn B E :=
  { row with incarnation.timers.persist := probeAt row }

/-- The row probes a closed window, and the time of the next probe has come. -/
def probeDue (row : conn.Conn B E) (now : U64) : Bool :=
  probing row && decide ((probeAt row).val ≤ now.val ∧ (probeAt row).val < seq.FAR.val)

theorem probeDue_iff {row : conn.Conn B E} {now : U64} : probeDue row now = true ↔
    probing row = true ∧ (probeAt row).val ≤ now.val ∧ (probeAt row).val < seq.FAR.val := by
  rw [probeDue, Bool.and_eq_true, decide_eq_true_eq]

/-- On a row that probes only the time decides. -/
theorem probeDue_of_probing {row : conn.Conn B E} {now : U64} (probes : probing row = true) :
    probeDue row now = decide ((probeAt row).val ≤ now.val ∧ (probeAt row).val < seq.FAR.val) := by
  rw [probeDue, probes, Bool.true_and]

/-- Once a probe has gone the next one is due as the persist timer runs out. -/
theorem unprobed_of_early {row : conn.Conn B E} {now : U64} (probes : probing row = true)
    (due : seq.reached row.incarnation.timers.persist now = ok true) (early : probeDue row now = false) :
    row.incarnation.retrans.probe_ms = 0#u64 := by
  by_contra probed
  rw [TcpLayerTier1.seq_reached_eq, ← probeAt_of_probed probed] at due
  exact Bool.false_ne_true (early.symm.trans (probeDue_iff.mpr ⟨probes, of_decide_eq_true (Library.ok_inj due)⟩))

end TcpEffect
