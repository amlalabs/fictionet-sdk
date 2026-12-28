import RfcFormTcpReading
import TcpLayer.Effect.Output.ProbeAt
import TcpLayer.Effect.Output.ResumeWait
import TcpLayer.Effect.Output.StartWait
import TcpLayer.Inv.TopInv.HoldLater
import TcpLayer.Inv.TopInv.OfFrame

/-! # The persist timer of a row that probes, after a tick

A tick leaves the persist timer of a row that probes a closed window after its clock (RFC 9293 section 3.8.6.1). A pull
that finds the row waiting since the window closed may set the timer back to the time of the first probe, which has
come then. Either way a probe that is not due leaves a timer that has not run out (`ProbePast.later`), and once a probe
has gone the next one waits for a tick (`ProbePast.unprobed_of_due`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopInv

variable {Bf Rn : Type} {at_ : U64} {row next : conn.Conn Bf Rn}

/-- The persist timer of a row that probes runs out after `at_`, or not before the first probe is due. -/
def ProbePast (at_ : U64) (row : conn.Conn Bf Rn) : Prop :=
  HasFourTuple row.state → row.state ≠ .TimeWait → TcpEffect.probing row = true →
    at_.val < row.timers.persist.val ∨ ((TcpEffect.probeAt row).val ≤ row.timers.persist.val ∧
      (row.retrans.probe_ms = 0#u64 ∨ row.timers.persist = seq.FAR))

theorem ProbePast.of_later (later : at_.val < row.timers.persist.val) : ProbePast at_ row :=
  fun _ _ _ => .inl later

/-- A persist timer that stands still. -/
theorem ProbePast.of_far (far : row.timers.persist = seq.FAR) : ProbePast at_ row :=
  fun _ _ _ => .inr ⟨(le_far _).trans_eq (congrArg UScalar.val far).symm, .inr far⟩

/-- `ProbePast` reads the state, what `probing` reads, the wait between probes, the time the window closed and the RTO.
The persist timer stays, or runs out after `at_`. -/
theorem ProbePast.frame (past : ProbePast at_ row) (state : next.state = row.state)
    (probing : TcpEffect.probing next = true → TcpEffect.probing row = true)
    (ms : next.retrans.probe_ms = row.retrans.probe_ms) (since : next.retrans.una_since = row.retrans.una_since)
    (rto : TcpEffect.rtoMs next = TcpEffect.rtoMs row)
    (persist : next.timers.persist = row.timers.persist ∨ at_.val < next.timers.persist.val) : ProbePast at_ next := by
  rcases persist with same | later
  · unfold ProbePast
    rw [state, same, TcpEffect.probeAt_congr ms since rto same, ms]
    exact fun four open_ on => past four open_ (probing on)
  · exact .of_later later

theorem ProbePast.mono {later : U64} (past : ProbePast later row) (le : at_.val ≤ later.val) : ProbePast at_ row :=
  fun four open_ on => (past four open_ on).imp_left le.trans_lt

/-- With no probe due the persist timer has not run out. -/
theorem ProbePast.later (past : ProbePast at_ row) (four : HasFourTuple row.state) (open_ : row.state ≠ .TimeWait)
    (on : TcpEffect.probing row = true) (before : at_.val < seq.FAR.val)
    (early : ¬ ((TcpEffect.probeAt row).val ≤ at_.val ∧ (TcpEffect.probeAt row).val < seq.FAR.val)) :
    at_.val < row.timers.persist.val :=
  (past four open_ on).elim id fun ⟨_, _⟩ => by omega

/-- A probe that is due before a tick owes it is the first one. -/
theorem ProbePast.unprobed_of_due (past : ProbePast at_ row) (four : HasFourTuple row.state)
    (open_ : row.state ≠ .TimeWait) (on : TcpEffect.probing row = true)
    (due : (TcpEffect.probeAt row).val ≤ at_.val ∧ (TcpEffect.probeAt row).val < seq.FAR.val) :
    row.retrans.probe_ms = 0#u64 := by
  by_contra probed
  have same : TcpEffect.probeAt row = row.timers.persist := TcpEffect.probeAt_of_probed probed
  rw [same] at due
  rcases past four open_ on with later | ⟨-, unprobed | far⟩
  · omega
  · exact probed unprobed
  · exact due.2.ne (congrArg UScalar.val far)

/-- A wait that starts once the window has closed ends no earlier than the first probe is due. -/
theorem ProbePast.waitedFrom (past : ProbePast at_ row) {since : U64}
    (closed : HasFourTuple row.state → row.send.window = 0#u64 → row.retrans.una_since.val ≤ since.val) :
    ProbePast at_ (TcpEffect.waitedFrom row since) := by
  rcases TcpEffect.waitTimersFrom_cases row since with same | ⟨-, unprobed, -, -, -, -, moved⟩
  · unfold TcpEffect.waitedFrom
    rw [same]
    exact past
  · intro four _ on
    have window : row.incarnation.send.window = 0#u64 := (TcpEffect.probing_iff.mp on).1
    refine .inr ⟨?_, .inl unprobed⟩
    rw [TcpEffect.probeAt_of_unprobed (row := TcpEffect.waitedFrom row since) unprobed]
    change _ ≤ (TcpEffect.waitTimersFrom row since).persist.val
    rw [moved]
    change _ ≤ (TcpEffect.persistFrom row since).val
    rw [TcpEffect.persistFrom_shut window, Library.u64_saturating_add_val, Library.u64_saturating_add_val]
    exact min_le_min_left _ (Nat.add_le_add_right (closed four window) _)

/-- What has waited since the window closed goes at the time of the first probe. -/
theorem ProbePast.resumed {iR : core.convert.AsRef Bf (Slice U8)} {iM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (past : ProbePast at_ row) (run : output.Conn.resume_wait iR iM eR eM row = ok next) : ProbePast at_ next := by
  cases (TcpEffect.resume_wait_effect _ _ _ _ _ _).mp run with
  | closed => exact past.waitedFrom fun _ _ => le_rfl
  | held => exact past.waitedFrom fun _ window => (congrArg UScalar.val (ite_eq_left window)).ge
  | nothing | fits => exact past

/-- What starts to wait now goes no earlier than the first probe. -/
theorem ProbePast.waited (past : ProbePast at_ row)
    (closed : HasFourTuple row.state → row.retrans.una_since.val ≤ row.now.val) :
    ProbePast at_ (TcpEffect.waitedRow row) := by
  unfold TcpEffect.waitedRow TcpEffect.waitTimers
  split
  · exact past.waitedFrom fun four _ => closed four
  · exact past

end TcpLayerTopInv
