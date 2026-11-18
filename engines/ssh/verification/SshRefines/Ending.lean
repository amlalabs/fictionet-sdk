import SshRefines.Transport

/-! # The inputs that end a connection

`invalidIdentification`, `transportError`, `disconnect` (the application's)
and `transportLost`, as whole steps of the translated engine. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View

variable {B N M A W : Type}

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

theorem live_of {m : Model B N M A} {c : SshSpec.Config} {s : engine.Ssh B W A N M}
    (hc : ¬ s.closed = true) : (view m c s).closed = false := by simpa [view] using hc

/-- An identified connection may end only with a reason a sender may use
(RFC 4253 section 11.1); an unidentified one with any. -/
theorem reason_valid {m : Model B N M A} {c : SshSpec.Config} {s : engine.Ssh B W A N M}
    {reason : Std.U32}
    (bad : ¬ (s.identification_sent = true ∧ Ssh.disconnectReasonSendable (u32 reason) = false)) :
    (view m c s).identificationSent = true →
      Ssh.disconnectReasonSendable (u32 reason) = true := by
  intro h
  simp only [view] at h
  cases hs : Ssh.disconnectReasonSendable (u32 reason)
  · exact absurd ⟨h, hs⟩ bad
  · rfl

theorem invalidIdentification_refines (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) (r : Rel m c s a)
    (laws : Laws bi wi ai m c s.world) :
    StepRefines bi wi ai m c .InvalidIdentification .invalidIdentification s a := by
  have hv := r.view
  subst hv
  by_cases hc : s.closed
  · refine not_taken (by simp [step.Ssh.step, step.Ssh.on_invalid_identification, hc]) ?_
    rintro ⟨t, st⟩
    cases st
    simp_all [view]
  obtain ⟨s', hd, wf', k, v⟩ := disconnect_spec bi wi ai m c s r.wf laws
    (by have := (r.room (by simpa using hc)).output; omega)
    (r.room (by simpa using hc)).notices engine.VERSION_NOT_SUPPORTED
  refine taken (s' := s') (obs := .None) r
    (by simp [step.Ssh.step, step.Ssh.on_invalid_identification, hc, hd]) wf' k.settings k.world ?_
  rw [v, show u32 engine.VERSION_NOT_SUPPORTED = 8 by simp only [engine.VERSION_NOT_SUPPORTED]; rfl]
  simpa [observation, SshSpec.observe] using SshSpec.Transition.step _ .invalidIdentification _
    valid (SshSpec.EngineStep.invalidIdentification _ (live_of hc))

theorem transportError_refines (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) (r : Rel m c s a)
    (laws : Laws bi wi ai m c s.world) (reason : Std.U32) :
    StepRefines bi wi ai m c (.TransportError reason) (.transportError (u32 reason)) s a := by
  have hv := r.view
  subst hv
  have sendable := reason_sendable_spec reason
  by_cases hc : s.closed
  · refine not_taken (by simp [step.Ssh.step, step.Ssh.on_transport_error, hc]) ?_
    rintro ⟨t, st⟩
    cases st
    simp_all [view]
  by_cases bad : s.identification_sent = true ∧ Ssh.disconnectReasonSendable (u32 reason) = false
  · refine not_taken (by simp [step.Ssh.step, step.Ssh.on_transport_error, hc, bad.1, sendable,
      bad.2]) ?_
    rintro ⟨t, st⟩
    cases st
    simp_all [view]
  obtain ⟨s', hd, wf', k, v⟩ := disconnect_spec bi wi ai m c s r.wf laws
    (by have := (r.room (by simpa using hc)).output; omega)
    (r.room (by simpa using hc)).notices reason
  have valid' := reason_valid (m := m) (c := c) bad
  refine taken (s' := s') (obs := .None) r ?_ wf' k.settings k.world ?_
  · by_cases hi : s.identification_sent
    · have hs := valid' (by simpa [view] using hi)
      simp [step.Ssh.step, step.Ssh.on_transport_error, hc, hi, sendable, hs, hd]
    · simp [step.Ssh.step, step.Ssh.on_transport_error, hc, hi, hd]
  rw [v]
  simpa [observation, SshSpec.observe] using SshSpec.Transition.step _ (.transportError _) _
    valid (SshSpec.EngineStep.transportError _ _ (live_of hc) valid')

/-- The application's DISCONNECT: refused exactly when the spec has no step
(closed, or an identified connection and a reason a sender may not use). -/
theorem disconnect_refines (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) (r : Rel m c s a)
    (laws : Laws bi wi ai m c s.world) (reason : Std.U32) :
    StepRefines bi wi ai m c (.Disconnect reason) (.disconnect (u32 reason)) s a := by
  have hv := r.view
  subst hv
  have sendable := reason_sendable_spec reason
  by_cases hc : s.closed
  · refine refused valid r (by simp [step.Ssh.step, step.Ssh.on_disconnect, hc]) rfl ?_
    rintro ⟨t, st⟩
    cases st
    simp_all [view]
  by_cases bad : s.identification_sent = true ∧ Ssh.disconnectReasonSendable (u32 reason) = false
  · refine refused valid r (by simp [step.Ssh.step, step.Ssh.on_disconnect, hc, bad.1,
      sendable, bad.2]) rfl ?_
    rintro ⟨t, st⟩
    cases st
    simp_all [view]
  obtain ⟨s', hd, wf', k, v⟩ := disconnect_spec bi wi ai m c s r.wf laws
    (by have := (r.room (by simpa using hc)).output; omega)
    (r.room (by simpa using hc)).notices reason
  have valid' := reason_valid (m := m) (c := c) bad
  refine taken (s' := s') (obs := .None) r ?_ wf' k.settings k.world ?_
  · by_cases hi : s.identification_sent
    · have hs := valid' (by simpa [view] using hi)
      simp [step.Ssh.step, step.Ssh.on_disconnect, hc, hi, sendable, hs, hd]
    · simp [step.Ssh.step, step.Ssh.on_disconnect, hc, hi, hd]
  rw [v]
  simpa [observation, SshSpec.observe] using SshSpec.Transition.step _ (.disconnect _) _
    valid (SshSpec.EngineStep.disconnect _ _ (live_of hc) valid')

/-- RFC 4253 section 11.1: the byte stream is gone. Committed output is
cancelled; a live connection stops with CONNECTION_LOST, a closed one keeps
only its close. The step is always taken. -/
theorem transportLost_refines (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) (r : Rel m c s a) :
    StepRefines bi wi ai m c .TransportLost .transportLost s a := by
  have hv := r.view
  subst hv
  have wf := r.wf
  obtain ⟨r0, hclear, held0, len0⟩ := clear_spec s.output _ wf.output
  have cap0 : 0 < r0.slots.val.length := by have := wf.caps.output; omega
  by_cases hc : s.closed
  · obtain ⟨r1, hpush, held1, len1⟩ := push_spec r0 [] held0 types.TransportOutput.Close
      (by simpa using cap0)
    refine taken (s' := { s with unaccounted := none, output := r1 }) (obs := .None) r
      (by simp [step.Ssh.step, step.Ssh.on_transport_lost, hclear, hc, hpush])
      { wf with output := ringWf_of_holds held1,
                caps := wf.caps.keep rfl (len1.trans len0) rfl rfl rfl rfl rfl rfl } rfl rfl ?_
    have after : view m c { s with unaccounted := none, output := r1 } =
        { view m c s with output := [.close], unaccounted := none } := by
      simp [view, ringList_of_holds held1, output]
    rw [after]
    simpa [observation, SshSpec.observe] using SshSpec.Transition.step _ .transportLost _ valid
      (SshSpec.EngineStep.transportLostClosed _ (by simpa [view] using hc))
  · let s1 := { s with unaccounted := none, output := r0 }
    have wf1 : Wf s1 := { wf with output := ringWf_of_holds held0,
                                  caps := wf.caps.keep rfl len0 rfl rfl rfl rfl rfl rfl }
    obtain ⟨s', hstop, wf', k, v⟩ := stop_spec bi wi ai m c s1 wf1
      (by simpa [s1, ringList_of_holds held0] using cap0)
      (r.room (by simpa using hc)).notices engine.CONNECTION_LOST
    refine taken (s' := s') (obs := .None) r
      (by simp [step.Ssh.step, step.Ssh.on_transport_lost, hclear, hc, s1] at hstop ⊢; simp [hstop])
      wf' k.settings k.world ?_
    have before : view m c s1 = { view m c s with output := [], unaccounted := none } := by
      simp [s1, view, ringList_of_holds held0]
    rw [v, before, show u32 engine.CONNECTION_LOST = Ssh.SSH_DISCONNECT_CONNECTION_LOST by simp only [engine.CONNECTION_LOST]; rfl]
    simpa [observation, SshSpec.observe] using SshSpec.Transition.step _ .transportLost _ valid
      (SshSpec.EngineStep.transportLost _ (live_of hc))

end SshRefines
