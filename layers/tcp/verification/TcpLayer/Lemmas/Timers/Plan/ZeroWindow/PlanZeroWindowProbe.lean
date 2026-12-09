import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Timers.Plan.ZeroWindow.PlanNewColdZero
import TcpLayer.Effect.Output.PlanNew
import TcpLayer.Effect.Output.PlanOwed
import TcpLayer.Effect.Output.PlanOpen
import TcpLayer.Effect.Output.Plan
import TcpLayer.Lemmas.PathRetry.PlanFacts

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersPlanZeroWindow

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

theorem plan_new_zero {row : conn.Conn B E} {p : output.Planned}
    (h : output.Conn.plan_new iR iM eR eM row = ok p)
    (hw : row.incarnation.send.window.val = 0)
    (hun : row.incarnation.send.una.val ≤ row.incarnation.send.next.val) : ZeroWinOk row p := by
  match (TcpEffect.plan_new_effect iR iM eR eM row p).mp h with
  | .ack_only (ack_ok := ho) (seg_ok := hs) .. =>
    exact seg_or_nothing_zero hs (plan_ack_text ho)
  | .cold (cold_ok := hc) .. =>
    exact plan_new_cold_zero hc hw hun
  | .warm_zero (text_ok := ht) .. =>
    exact plan_new_text_zero ht rfl hw hun
  | .warm_pos (sendable_ok := hs) (text_ok := ht) .. =>
    exact plan_new_text_zero ht (sendable_unsent_zero hs hw hun) hw hun

/-! ## The planner -/

theorem plan_owed_zero (lwE : PoolProofs.Lawful eR eM) {row : conn.Conn B E} {p : output.Planned}
    (h : output.Conn.plan_owed iR iM eR eM row = ok p)
    (hlen : row.sacked.len.val ≤ (lwE.view row.sacked.rows).length)
    (hw : row.incarnation.send.window.val = 0)
    (hun : row.incarnation.send.una.val ≤ row.incarnation.send.next.val) : ZeroWinOk row p := by
  match (TcpEffect.plan_owed_effect iR iM eR eM row p).mp h with
  | .none (new_ok := hnew) .. =>
    exact plan_new_zero hnew hw hun
  | .direct (resend_some := ho) .. =>
    have hr := plan_resend_zero lwE ho hlen hw
    intro pl hpl hpos
    cases hpl
    rcases hr _ rfl with q0 | ⟨q1, qs, qn, _⟩
    · omega
    · exact ⟨q1, qs, Or.inr qn⟩
  | .held .. =>
    intro pl hpl _
    cases hpl
  | .held_ack (ack_some := ho1) .. =>
    have hack := plan_ack_text ho1
    intro pl hpl hpos
    cases hpl
    exact (zero_text_absurd (hack _ rfl) hpos).elim

theorem plan_open_zero (lwE : PoolProofs.Lawful eR eM) {row : conn.Conn B E} {p : output.Planned}
    (h : output.Conn.plan_open iR iM eR eM row = ok p)
    (hlen : row.sacked.len.val ≤ (lwE.view row.sacked.rows).length)
    (hw : row.incarnation.send.window.val = 0)
    (hun : row.incarnation.send.una.val ≤ row.incarnation.send.next.val) : ZeroWinOk row p := by
  cases (TcpEffect.plan_open_effect iR iM eR eM row _).mp h with
  | syn _ ho h => exact seg_or_nothing_zero h (plan_syn_text ho)
  | pathRetry _ _ _ retry _ =>
    have := TcpLayerPathRetryPlan.window_pos retry; omega
  | pathRetryAck _ _ _ retry _ _ =>
    have := TcpLayerPathRetryPlan.window_pos retry; omega
  | pathRetryHeld _ _ _ retry _ _ =>
    have := TcpLayerPathRetryPlan.window_pos retry; omega
  | fresh _ _ _ h => exact plan_new_zero h hw hun
  | owed _ _ h => exact plan_owed_zero lwE h hlen hw hun

/-- **Text planned into a zero send window** (RFC 9293 section 3.8.6.1). On a
row whose send window is zero, with SND.UNA <= SND.NXT and the SACK
scoreboard's length within its storage, every segment `output.Conn.plan`
returns with text carries one octet at SND.NXT, and only once the persist
timer has run out. -/
theorem plan_zero_window (lwE : PoolProofs.Lawful eR eM) {row : conn.Conn B E}
    {p : output.Planned}
    (h : output.Conn.plan iR iM eR eM row = ok p)
    (hlen : row.sacked.len.val ≤ (lwE.view row.sacked.rows).length)
    (hw : row.incarnation.send.window.val = 0)
    (hun : row.incarnation.send.una.val ≤ row.incarnation.send.next.val) : ZeroWinOk row p := by
  cases (TcpEffect.plan_effect iR iM eR eM row _).mp h with
  | ack _ ho h => exact seg_or_nothing_zero h (plan_ack_text ho)
  | syn _ ho h => exact seg_or_nothing_zero h (plan_syn_text ho)
  | synReceived _ h => exact plan_syn_received_zero h
  | opened _ h => exact plan_open_zero lwE h hlen hw hun

/-- **The zero-window probe at SND.UNA.** Every text segment planned into a zero send window is
one octet at SND.UNA: the zero-window probe of RFC 9293 section 3.8.6.1. The persist probe goes
only with SND.MAX = SND.UNA (`plan_new`, `plan_owed`), so with SND.UNA <= SND.NXT <= SND.MAX it
is at SND.UNA. -/
theorem plan_zero_window_probe (lwE : PoolProofs.Lawful eR eM) {row : conn.Conn B E}
    {p : output.Planned}
    (h : output.Conn.plan iR iM eR eM row = ok p)
    (hlen : row.sacked.len.val ≤ (lwE.view row.sacked.rows).length)
    (hw : row.incarnation.send.window.val = 0)
    (hun : row.incarnation.send.una.val ≤ row.incarnation.send.next.val)
    (hnm : row.incarnation.send.next.val ≤ row.incarnation.send.max.val) :
    ∀ pl, p = output.Planned.Segment pl → 0 < pl.text.val →
      pl.text.val = 1 ∧ pl.seq = row.incarnation.send.una := by
  intro pl hpl hpos
  obtain ⟨h1, h2, ⟨_, h3⟩ | h3⟩ := plan_zero_window lwE h hlen hw hun pl hpl hpos
  · refine ⟨h1, h2.trans (UScalar.eq_of_val_eq ?_)⟩
    have := congrArg UScalar.val h3
    omega
  · exact ⟨h1, h2.trans h3⟩

/-- **The zero-window probe at SND.UNA, from the planner alone.** On a row whose send window is
zero, with SND.UNA <= SND.NXT <= SND.MAX, every text segment `output.Conn.plan` returns is one
octet at SND.UNA: a persist probe goes only with SND.MAX = SND.UNA, and the retransmission
timer's probe with SND.NXT = SND.UNA (RFC 9293 section 3.8.6.1). -/
theorem plan_zero_window_una (lwE : PoolProofs.Lawful eR eM) {row : conn.Conn B E}
    {pl : output.Plan}
    (h : output.Conn.plan iR iM eR eM row = ok (.Segment pl))
    (hlen : row.sacked.len.val ≤ (lwE.view row.sacked.rows).length)
    (hw : row.incarnation.send.window.val = 0)
    (hun : row.incarnation.send.una.val ≤ row.incarnation.send.next.val)
    (hnm : row.incarnation.send.next.val ≤ row.incarnation.send.max.val)
    (hpos : 0 < pl.text.val) :
    pl.text.val = 1 ∧ pl.seq = row.incarnation.send.una := by
  obtain ⟨h1, h2, ⟨-, hmu⟩ | h3⟩ := plan_zero_window lwE h hlen hw hun pl rfl hpos
  · refine ⟨h1, h2.trans (UScalar.eq_of_val_eq ?_)⟩
    have := congrArg UScalar.val hmu
    omega
  · exact ⟨h1, h2.trans h3⟩

end TcpLayerTopTimersPlanZeroWindow
