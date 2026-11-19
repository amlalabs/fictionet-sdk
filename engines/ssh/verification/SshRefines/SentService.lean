import SshRefines.Flush
import SshRefines.Tick

/-! # Effects of sending service messages (RFC 4252 section 5)

More arms of `SshSpec.sentEffects`, for the service queue's flush
(`flushService`): `sent_pause_spec` (PK_OK and PASSWD_CHANGEREQ end the
pause), `sent_disconnect_spec` (our DISCONNECT stops the connection),
`sent_success_spec` (SUCCESS starts the service once, RFC 4252 section 5.1)
and `sent_failure_spec` (FAILURE counts a failed attempt and disconnects past
the limit, RFC 4252 section 4). The failure counter is a machine counter
below 2^64 (owner decision 1, `FailureFits`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View

variable {B N M A W : Type}

/-- The failure counter stays below 2^64 (owner decision 1). -/
def FailureFits (a : SshSpec.State) : Prop := a.auth.failures + 1 < 2 ^ 64

theorem sent_pause_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (x : Ssh.Msg)
    (pause : (∃ a b, x = .userauthPkOk a b) ∨ (∃ a b, x = .userauthPasswdChangereq a b)) :
    ∃ s', engine.Ssh.sent_effects bi wi ai s .UserauthPause = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = SshSpec.sentEffects c (view m c s) x := by
  refine ⟨_, rfl, { wf with caps := wf.caps.keep rfl rfl rfl rfl rfl rfl rfl rfl }, ⟨rfl, rfl⟩,
    ?_⟩
  rcases pause with ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ <;>
    simp [SshSpec.sentEffects, view, authentication]

theorem sent_disconnect_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s)
    (fitsOutput : (ringList s.output).length < s.output.slots.val.length)
    (fitsNotices : (ringList s.notices).length < s.notices.slots.val.length)
    (reason : Std.U32) (desc lang : Ssh.Bytes) :
    ∃ s', engine.Ssh.sent_effects bi wi ai s (.Disconnect reason) = ok s' ∧ Wf s' ∧
      Keeps s s' ∧
      view m c s' = SshSpec.sentEffects c (view m c s) (.disconnect (u32 reason) desc lang) := by
  obtain ⟨s', h, w', k, v⟩ := stop_spec bi wi ai m c s wf fitsOutput fitsNotices reason
  exact ⟨s', h, w', k, by rw [v]; rfl⟩

/-- RFC 4252 section 5.1: SUCCESS starts the service once. -/
theorem sent_success_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (laws : Laws bi wi ai m c s.world)
    (fitsNotices : (ringList s.notices).length < s.notices.slots.val.length) :
    ∃ s', engine.Ssh.sent_effects bi wi ai s .UserauthSuccess = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = SshSpec.sentEffects c (view m c s) .userauthSuccess := by
  obtain ⟨r', hpush, hheld, hlen⟩ := push_spec s.notices _ wf.notices
    (types.Notice.Authenticated s.auth.user s.auth.service) fitsNotices
  refine ⟨{ s with notices := r', auth := { s.auth with busy := false, continuation := false,
                                                        accepted := true } },
    by simp [engine.Ssh.sent_effects, laws.cloneBytes, hpush],
    { wf with notices := ringWf_of_holds hheld,
              caps := wf.caps.keep rfl rfl hlen rfl rfl rfl rfl rfl }, ⟨rfl, rfl⟩, ?_⟩
  simp [SshSpec.sentEffects, view, authentication, ringList_of_holds hheld, notice]

/-- RFC 4252 section 4: a failed attempt counts unless it was a partial
success, and a count past the limit disconnects (NO_MORE_AUTH_METHODS). -/
theorem sent_failure_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (laws : Laws bi wi ai m c s.world)
    (ag : Agrees s.settings c)
    (fitsOutput : (ringList s.output).length + 1 < s.output.slots.val.length)
    (fitsNotices : (ringList s.notices).length < s.notices.slots.val.length)
    (names : List Ssh.Bytes) (partialSuccess : Bool)
    (count : partialSuccess = false → FailureFits (view m c s)) :
    ∃ s', engine.Ssh.sent_effects bi wi ai s (.UserauthFailure partialSuccess) = ok s' ∧
      Wf s' ∧ Keeps s s' ∧
      view m c s' =
        SshSpec.sentEffects c (view m c s) (.userauthFailure names partialSuccess) := by
  obtain ⟨i, hi, hiv⟩ : ∃ i : Std.U64, (if partialSuccess then ok s.auth.failures
      else s.auth.failures + 1#u64) = ok i ∧
      i.val = s.auth.failures.val + (if partialSuccess then 0 else 1) := by
    cases partialSuccess with
    | true => exact ⟨_, rfl, by simp⟩
    | false =>
      have fits := count rfl
      unfold FailureFits at fits
      simp only [view, authentication] at fits
      obtain ⟨i, hi, hiv⟩ := ok_of_spec (U64.add_spec (x := s.auth.failures) (y := 1#u64)
        (by scalar_tac))
      exact ⟨i, by simpa using hi, by simpa using hiv⟩
  let t : engine.Ssh B W A N M :=
    { s with auth := { s.auth with busy := false, continuation := false, failures := i } }
  have wt : Wf t := { wf with caps := wf.caps.keep rfl rfl rfl rfl rfl rfl rfl rfl }
  have vt : view m c t = { view m c s with
      auth := { (view m c s).auth with
        busy := false, continuation := false,
        failures := (view m c s).auth.failures + (if partialSuccess then 0 else 1) } } := by
    simp [t, view, authentication, hiv]
  have over : (i > s.settings.max_failures) ↔ (view m c t).auth.failures > c.maxFailures := by
    rw [vt, ag.maxFailures]
    simp only [GT.gt, UScalar.lt_equiv, hiv, view, authentication]
  by_cases hover : i > s.settings.max_failures
  · obtain ⟨s', h, w', k, v⟩ := disconnect_spec bi wi ai m c t wt laws fitsOutput fitsNotices
      engine.NO_MORE_AUTH_METHODS
    refine ⟨s', by simp only [engine.Ssh.sent_effects, hi, bind_ok, hover, ↓reduceIte]; exact h,
      w', Keeps.trans (⟨rfl, rfl⟩ : Keeps s t) k, ?_⟩
    rw [v, no_more_auth_methods]
    have over' := over.mp hover
    rw [vt] at over' ⊢
    simp only [SshSpec.sentEffects]
    simp only [over', ↓reduceIte]
  · refine ⟨t, by simp only [engine.Ssh.sent_effects, hi, bind_ok, hover, ↓reduceIte]; rfl, wt,
      ⟨rfl, rfl⟩, ?_⟩
    have over' : ¬ (view m c t).auth.failures > c.maxFailures := fun h => hover (over.mpr h)
    rw [vt] at over' ⊢
    simp only [SshSpec.sentEffects]
    simp only [over', ↓reduceIte]

end SshRefines

#print axioms SshRefines.sent_success_spec
#print axioms SshRefines.sent_failure_spec
