module
public import SshEngine
public import Spec
@[expose] public section

open Aeneas Aeneas.Std Result

namespace SshProofs

def phase : ssh_engine.State → SshSpec.Phase
  | .Version => .version
  | .Algorithms => .algorithms
  | .Exchange => .exchange
  | .NewKeys => .newKeys
  | .Service => .service
  | .Authentication => .authentication
  | .Connection => .connection
  | .Closed => .closed

def message : ssh_engine.Message → SshSpec.Message
  | .Version => .version
  | .Algorithms => .algorithms
  | .Exchange => .exchange
  | .NewKeys => .newKeys
  | .Service => .service
  | .Authentication => .authentication
  | .Authenticated => .authenticated
  | .Connection => .connection
  | .Ignore => .ignore
  | .Disconnect => .disconnect

theorem transition_refines (s : ssh_engine.State) (m : ssh_engine.Message) (next)
    (h : ssh_engine.transition s m = ok (some next)) :
    SshSpec.PhaseStep (phase s) (message m) (phase next) := by
  cases s <;> cases m <;> simp_all [ssh_engine.transition]
  all_goals subst next
  all_goals simp only [phase, message]
  all_goals first
    | exact .version
    | exact .algorithms
    | exact .exchange
    | exact .newKeys _ (Or.inl rfl)
    | exact .service
    | exact .authentication
    | exact .authenticated
    | exact .connection
    | apply SshSpec.PhaseStep.rekey; simp
    | apply SshSpec.PhaseStep.ignore <;> decide
    | apply SshSpec.PhaseStep.disconnect; decide

theorem transition_total (s : ssh_engine.State) (m : ssh_engine.Message) :
    ∃ result, ssh_engine.transition s m = ok result := by
  cases s <;> cases m <;> simp [ssh_engine.transition]

theorem closed_has_no_transition (m : ssh_engine.Message) :
    ssh_engine.transition .Closed m = ok none := by
  simp [ssh_engine.transition]

theorem connection_requires_connection (s next : ssh_engine.State)
    (h : ssh_engine.transition s .Connection = ok (some next)) :
    s = .Connection ∧ next = .Connection := by
  cases s <;> simp_all [ssh_engine.transition]

theorem authentication_requires_authentication (s next : ssh_engine.State)
    (h : ssh_engine.transition s .Authenticated = ok (some next)) :
    s = .Authentication ∧ next = .Connection := by
  cases s <;> simp_all [ssh_engine.transition]

theorem increase_total (window bytes : U32) :
    ∃ result, ssh_engine.increase window bytes = ok result := by
  exact ⟨_, rfl⟩

theorem decrease_total (window bytes packet : U32) :
    ∃ result, ssh_engine.decrease window bytes packet = ok result := by
  unfold ssh_engine.decrease
  split <;> exact ⟨_, rfl⟩

theorem increase_exact (window bytes result : U32)
    (h : ssh_engine.increase window bytes = ok (some result)) :
    result.val = window.val + bytes.val := by
  simp only [ssh_engine.increase, Result.ok.injEq] at h
  have spec := U32.checked_add_bv_spec window bytes
  simp only [h] at spec
  exact spec.2.1

theorem increase_rejects_overflow (window bytes : U32)
    (h : SshSpec.limit < window.val + bytes.val) :
    ssh_engine.increase window bytes = ok none := by
  simp only [ssh_engine.increase]
  have spec := U32.checked_add_bv_spec window bytes
  cases he : U32.checked_add window bytes with
  | none => rfl
  | some value =>
    simp only [he] at spec
    simp [SshSpec.limit] at h
    scalar_tac

theorem decrease_exact (window bytes packet result : U32)
    (h : ssh_engine.decrease window bytes packet = ok (some result)) :
    bytes.val ≤ packet.val ∧ result.val + bytes.val = window.val := by
  unfold ssh_engine.decrease at h
  split at h
  · simp_all
  · have spec := U32.checked_sub_bv_spec window bytes
    simp only [Result.ok.injEq] at h
    simp only [h] at spec
    scalar_tac

theorem channel_preserves_bounds (packet : Nat) (before after : SshSpec.Channel)
    (input : SshSpec.ChannelMessage) (h : SshSpec.Bounded before)
    (step : SshSpec.ChannelStep packet before input (some after)) :
    SshSpec.Bounded after := by
  cases step <;> simp_all [SshSpec.Bounded] <;> omega

theorem wrapping_control_violates_credit :
    (SshSpec.limit + 1) % (2 ^ 32) ≠ SshSpec.limit + 1 := by
  norm_num [SshSpec.limit]

end SshProofs
