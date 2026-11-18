import SshRefines.Transport

/-! # The inputs that end a connection

`invalidIdentification`, `transportError`, `disconnect` (the application's)
and `transportLost`, as whole steps of the translated engine. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View

variable {B N M A W : Type}

/-- Room in the queues for what one step can add: the machine-integer
bridge. A queue of `Usize.max` entries cannot be allocated, so in any run
these hold; the concrete run in `SshRefines.Run` meets them. -/
structure Fits (a : SshSpec.State) : Prop where
  output : a.output.length + 2 < Usize.max
  notices : a.notices.length + 2 < Usize.max

theorem u32_toNat (x : Std.U32) : (u32 x).toNat = x.val := rfl

/-- RFC 4253 section 11.1: the translated test is `Ssh.disconnectReasonSendable`. -/
theorem reason_sendable_spec (r : Std.U32) :
    step.reason_sendable r = ok (Ssh.disconnectReasonSendable (u32 r)) := by
  have key : Ssh.disconnectReasonSendable (u32 r) =
      ((decide (1 ≤ r.val) && decide (r.val ≤ 15)) || decide (4261412864 ≤ r.val)) := by
    simp only [Ssh.disconnectReasonSendable, UInt32.le_iff_toNat_le, u32_toNat]
    rfl
  rw [key]
  have e1 : (1#u32 ≤ r) ↔ 1 ≤ r.val := by constructor <;> intro h <;> scalar_tac
  have e2 : (r ≤ 15#u32) ↔ r.val ≤ 15 := by constructor <;> intro h <;> scalar_tac
  have e3 : (r ≥ 4261412864#u32) ↔ 4261412864 ≤ r.val := by
    constructor <;> intro h <;> scalar_tac
  unfold step.reason_sendable
  by_cases h1 : 1 ≤ r.val <;> by_cases h2 : r.val ≤ 15 <;> by_cases h3 : 4261412864 ≤ r.val <;>
    simp [e1, e2, e3, h1, h2, h3]

theorem rel_after {m : Model B N M A} {c : SshSpec.Config} {s s' : engine.Ssh B W A N M}
    (ag : Agrees s.settings c) (wf : Wf s') (k : Keeps s s') : Rel m c s' (view m c s') :=
  ⟨wf, by rw [k.settings]; exact ag, rfl⟩

theorem live_of {m : Model B N M A} {c : SshSpec.Config} {s : engine.Ssh B W A N M}
    (hc : ¬ s.closed = true) : (view m c s).closed = false := by simpa [view] using hc

theorem invalidIdentification_refines (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) (r : Rel m c s a)
    (laws : Laws bi wi m c s.world) (fits : Fits a) :
    StepRefines bi wi ai m c .InvalidIdentification .invalidIdentification s a := by
  obtain ⟨wf, ag, rfl⟩ := r
  by_cases hc : s.closed
  · exact ⟨none, s, by simp [step.Ssh.step, step.Ssh.on_invalid_identification, hc], rfl⟩
  obtain ⟨s', hd, wf', k, v⟩ := disconnect_spec bi wi ai m c s wf laws
    (by have := fits.output; simp [view] at this; omega)
    (by have := fits.notices; simp [view] at this; omega) engine.VERSION_NOT_SUPPORTED
  refine ⟨some .None, s', by simp [step.Ssh.step, step.Ssh.on_invalid_identification, hc, hd], ?_⟩
  refine ⟨_, ?_, rel_after ag wf' k, k.world⟩
  rw [v, show u32 engine.VERSION_NOT_SUPPORTED = 8 by simp only [engine.VERSION_NOT_SUPPORTED]; rfl]
  simpa [observation, SshSpec.observe] using SshSpec.Transition.step _ .invalidIdentification _
    valid (SshSpec.EngineStep.invalidIdentification _ (live_of hc))

theorem transportError_refines (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) (r : Rel m c s a)
    (laws : Laws bi wi m c s.world) (fits : Fits a) (reason : Std.U32) :
    StepRefines bi wi ai m c (.TransportError reason) (.transportError (u32 reason)) s a := by
  obtain ⟨wf, ag, rfl⟩ := r
  by_cases hc : s.closed
  · exact ⟨none, s, by simp [step.Ssh.step, step.Ssh.on_transport_error, hc], rfl⟩
  have sendable := reason_sendable_spec reason
  by_cases bad : s.identification_sent = true ∧ Ssh.disconnectReasonSendable (u32 reason) = false
  · exact ⟨none, s, by simp [step.Ssh.step, step.Ssh.on_transport_error, hc, bad.1, sendable,
      bad.2], rfl⟩
  obtain ⟨s', hd, wf', k, v⟩ := disconnect_spec bi wi ai m c s wf laws
    (by have := fits.output; simp [view] at this; omega)
    (by have := fits.notices; simp [view] at this; omega) reason
  have valid' : (view m c s).identificationSent = true →
      Ssh.disconnectReasonSendable (u32 reason) = true := by
    intro h
    simp only [view] at h
    cases hs : Ssh.disconnectReasonSendable (u32 reason)
    · exact absurd ⟨h, hs⟩ bad
    · rfl
  refine ⟨some .None, s', ?_, ?_⟩
  · by_cases hi : s.identification_sent
    · have hs := valid' (by simpa [view] using hi)
      simp [step.Ssh.step, step.Ssh.on_transport_error, hc, hi, sendable, hs, hd]
    · simp [step.Ssh.step, step.Ssh.on_transport_error, hc, hi, hd]
  refine ⟨_, ?_, rel_after ag wf' k, k.world⟩
  rw [v]
  simpa [observation, SshSpec.observe] using SshSpec.Transition.step _ (.transportError _) _
    valid (SshSpec.EngineStep.transportError _ _ (live_of hc) valid')

/-- The application's DISCONNECT: refused exactly when the spec has no step
(closed, or an identified connection and a reason a sender may not use). -/
theorem disconnect_refines (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) (r : Rel m c s a)
    (laws : Laws bi wi m c s.world) (fits : Fits a) (reason : Std.U32) :
    StepRefines bi wi ai m c (.Disconnect reason) (.disconnect (u32 reason)) s a := by
  obtain ⟨wf, ag, rfl⟩ := r
  have sendable := reason_sendable_spec reason
  have none_step : (s.closed = true ∨
      (s.identification_sent = true ∧ Ssh.disconnectReasonSendable (u32 reason) = false)) →
      ¬ ∃ t, SshSpec.EngineStep c (view m c s) (.disconnect (u32 reason)) t := by
    rintro h ⟨t, st⟩
    cases st with
    | disconnect _ live reasonValid =>
      rcases h with h | ⟨hi, hs⟩
      · simp [view, h] at live
      · have := reasonValid (by simpa [view] using hi)
        rw [hs] at this
        exact Bool.false_ne_true this
  by_cases hc : s.closed
  · refine ⟨some .Refused, s, by simp [step.Ssh.step, step.Ssh.on_disconnect, hc], ?_⟩
    exact ⟨_, SshSpec.Transition.refused _ _ valid rfl (none_step (Or.inl hc)), ⟨wf, ag, rfl⟩, rfl⟩
  by_cases bad : s.identification_sent = true ∧ Ssh.disconnectReasonSendable (u32 reason) = false
  · refine ⟨some .Refused, s, by simp [step.Ssh.step, step.Ssh.on_disconnect, hc, bad.1,
      sendable, bad.2], ?_⟩
    exact ⟨_, SshSpec.Transition.refused _ _ valid rfl (none_step (Or.inr bad)), ⟨wf, ag, rfl⟩, rfl⟩
  obtain ⟨s', hd, wf', k, v⟩ := disconnect_spec bi wi ai m c s wf laws
    (by have := fits.output; simp [view] at this; omega)
    (by have := fits.notices; simp [view] at this; omega) reason
  have valid' : (view m c s).identificationSent = true →
      Ssh.disconnectReasonSendable (u32 reason) = true := by
    intro h
    simp only [view] at h
    cases hs : Ssh.disconnectReasonSendable (u32 reason)
    · exact absurd ⟨h, hs⟩ bad
    · rfl
  refine ⟨some .None, s', ?_, ?_⟩
  · by_cases hi : s.identification_sent
    · have hs := valid' (by simpa [view] using hi)
      simp [step.Ssh.step, step.Ssh.on_disconnect, hc, hi, sendable, hs, hd]
    · simp [step.Ssh.step, step.Ssh.on_disconnect, hc, hi, hd]
  refine ⟨_, ?_, rel_after ag wf' k, k.world⟩
  rw [v]
  simpa [observation, SshSpec.observe] using SshSpec.Transition.step _ (.disconnect _) _
    valid (SshSpec.EngineStep.disconnect _ _ (live_of hc) valid')

/-- RFC 4253 section 11.1: the byte stream is gone. Committed output is
cancelled; a live connection stops with CONNECTION_LOST, a closed one keeps
only its close. -/
theorem transportLost_refines (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) (r : Rel m c s a) (fits : Fits a) :
    StepRefines bi wi ai m c .TransportLost .transportLost s a := by
  obtain ⟨wf, ag, rfl⟩ := r
  obtain ⟨r0, hclear, held0⟩ := clear_spec s.output _ wf.output
  by_cases hc : s.closed
  · obtain ⟨r1, hpush, held1⟩ := push_spec r0 [] held0 types.TransportOutput.Close
      (by simp; scalar_tac)
    refine ⟨some .None, { s with unaccounted := none, output := r1 },
      by simp [step.Ssh.step, step.Ssh.on_transport_lost, hclear, hc, hpush], ?_⟩
    refine ⟨_, ?_, ⟨{ wf with output := ringWf_of_holds held1 }, ag, rfl⟩, rfl⟩
    have after : view m c { s with unaccounted := none, output := r1 } =
        { view m c s with output := [.close], unaccounted := none } := by
      simp [view, ringList_of_holds held1, output]
    rw [after]
    simpa [observation, SshSpec.observe] using SshSpec.Transition.step _ .transportLost _ valid
      (SshSpec.EngineStep.transportLostClosed _ (by simpa [view] using hc))
  · let s1 := { s with unaccounted := none, output := r0 }
    have wf1 : Wf s1 := { wf with output := ringWf_of_holds held0 }
    obtain ⟨s', hstop, wf', k, v⟩ := stop_spec bi wi ai m c s1 wf1
      (by simp [s1, ringList_of_holds held0]; scalar_tac)
      (by have := fits.notices; simp [view] at this; simp [s1]; omega) engine.CONNECTION_LOST
    refine ⟨some .None, s', by simp [step.Ssh.step, step.Ssh.on_transport_lost, hclear, hc, s1] at hstop ⊢; simp [hstop], ?_⟩
    refine ⟨_, ?_, rel_after ag wf' ⟨k.settings, k.world⟩, k.world⟩
    have before : view m c s1 = { view m c s with output := [], unaccounted := none } := by
      simp [s1, view, ringList_of_holds held0]
    rw [v, before, show u32 engine.CONNECTION_LOST = Ssh.SSH_DISCONNECT_CONNECTION_LOST by simp only [engine.CONNECTION_LOST]; rfl]
    simpa [observation, SshSpec.observe] using SshSpec.Transition.step _ .transportLost _ valid
      (SshSpec.EngineStep.transportLost _ (live_of hc))

end SshRefines
