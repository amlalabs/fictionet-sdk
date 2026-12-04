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
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Plan.ZeroWindow.PlanNewColdZero

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok min64_val max64_val sub0_val)
open TcpLayerTopTimersPlan (first_hole_total)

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
  unfold output.Conn.plan_new at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · obtain ⟨o, ho, h⟩ := bind_ok_inv h
      exact seg_or_nothing_zero h (plan_ack_text ho)
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      split at h
      · exact (plan_new_cold_zero h hw hun).of_same rfl rfl rfl rfl rfl
      · obtain ⟨⟨_, text⟩, ht, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        have t0 : text.val = 0 := by
          split at ht
          · obtain ⟨t1, ht1, ht⟩ := bind_ok_inv ht
            have t10 := sendable_unsent_zero ht1 hw hun
            have e := Prod.mk.inj (ok_inj ht)
            rw [← e.2]
            exact t10
          · have e := Prod.mk.inj (ok_inj ht)
            rw [← e.2]
            decide
        exact (plan_new_text_zero h t0 hw hun).of_same rfl rfl rfl rfl rfl
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    split at h
    · exact plan_new_cold_zero h hw hun
    · obtain ⟨⟨_, text⟩, ht, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      have t0 : text.val = 0 := by
        split at ht
        · obtain ⟨t1, ht1, ht⟩ := bind_ok_inv ht
          have t10 := sendable_unsent_zero ht1 hw hun
          have e := Prod.mk.inj (ok_inj ht)
          rw [← e.2]
          exact t10
        · have e := Prod.mk.inj (ok_inj ht)
          rw [← e.2]
          decide
      exact (plan_new_text_zero h t0 hw hun).of_same rfl rfl rfl rfl rfl

/-! ## The planner -/

theorem plan_owed_zero (lwE : PoolProofs.Lawful eR eM) {row : conn.Conn B E} {p : output.Planned}
    (h : output.Conn.plan_owed iR iM eR eM row = ok p)
    (hlen : row.sacked.len.val ≤ (lwE.view row.sacked.rows).length)
    (hw : row.incarnation.send.window.val = 0)
    (hun : row.incarnation.send.una.val ≤ row.incarnation.send.next.val) : ZeroWinOk row p := by
  unfold output.Conn.plan_owed at h
  obtain ⟨o, ho, h⟩ := bind_ok_inv h
  have hr := plan_resend_zero lwE ho hlen hw
  cases o with
  | none =>
    have h' : output.Conn.plan_new iR iM eR eM row = ok p := h
    exact plan_new_zero h' hw hun
  | some q =>
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    intro pl hpl hpos
    split at h
    · obtain ⟨o1, ho1, h⟩ := bind_ok_inv h
      have hack := plan_ack_text ho1
      cases o1 with
      | none =>
        have h' : ok output.Planned.Held = ok p := h
        rw [← ok_inj h'] at hpl
        cases hpl
      | some a =>
        have h' : ok (output.Planned.Segment a) = ok p := h
        rw [← ok_inj h'] at hpl
        cases hpl
        exact (zero_text_absurd (hack _ rfl) hpos).elim
    · rw [← ok_inj h] at hpl
      cases hpl
      rcases hr _ rfl with q0 | ⟨q1, qs, qn, _⟩
      · omega
      · exact ⟨q1, qs, Or.inr qn⟩

theorem plan_open_zero (lwE : PoolProofs.Lawful eR eM) {row : conn.Conn B E} {p : output.Planned}
    (h : output.Conn.plan_open iR iM eR eM row = ok p)
    (hlen : row.sacked.len.val ≤ (lwE.view row.sacked.rows).length)
    (hw : row.incarnation.send.window.val = 0)
    (hun : row.incarnation.send.una.val ≤ row.incarnation.send.next.val) : ZeroWinOk row p := by
  unfold output.Conn.plan_open at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨o, ho, h⟩ := bind_ok_inv h
    exact seg_or_nothing_zero h (plan_syn_text ho)
  · obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · exact (plan_new_zero h hw hun).of_same rfl rfl rfl rfl rfl
    · exact (plan_owed_zero lwE h hlen hw hun).of_same rfl rfl rfl rfl rfl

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
  unfold output.Conn.plan at h
  split at h
  all_goals first
    | exact plan_open_zero lwE h hlen hw hun
    | exact plan_syn_received_zero h
    | (obtain ⟨o, ho, h⟩ := bind_ok_inv h; first | exact seg_or_nothing_zero h (plan_ack_text ho) | exact seg_or_nothing_zero h (plan_syn_text ho))

#print axioms plan_zero_window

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

#print axioms plan_zero_window_probe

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

#print axioms plan_zero_window_una

end TcpLayerTopTimersPlanZeroWindow
