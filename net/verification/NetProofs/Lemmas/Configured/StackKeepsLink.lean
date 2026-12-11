import StackProofs.Effect.Stack.Configure6
import StackProofs.Effect.Stack.SyncLinkDue
import Library

/-! # Stack steps of `configure` that keep the link

`configure6` reads the link (address reports, the default router, whether
IPv6 is disabled) and changes IP and the stack's own records alone;
`sync_link_due` copies the link's deadline into the stack. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace NetConfigured

variable {R MB : Usize}

/-- `configure6` keeps the link and the clock. -/
theorem configure6_keeps {s s' : Stack R MB} (run : Stack.configure6 s = ok s') :
    s'.link = s.link ∧ s'.last_now = s.last_now := by
  rw [StackEffect.configure6_eq] at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨lk, _⟩, pair, run⟩ := Library.bind_ok_inv run
  have same : lk = s.link := by
    split at pair
    · exact (Prod.mk.inj (Library.ok_inj pair)).1.symm
    · obtain ⟨_, -, pair⟩ := Library.bind_ok_inv pair
      exact (Prod.mk.inj (Library.ok_inj pair)).1.symm
  dsimp only at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
  iterate 23 obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  exact ⟨same, rfl⟩

/-- `configure6` keeps the link. -/
theorem configure6_link {s s' : Stack R MB} (run : Stack.configure6 s = ok s') : s'.link = s.link :=
  (configure6_keeps run).1

/-- `sync_link_due` keeps the link. -/
theorem sync_link_due_link {s s' : Stack R MB} (run : Stack.sync_link_due s = ok s') : s'.link = s.link := by
  rw [StackEffect.sync_link_due_eq] at run
  split at run <;> (cases Library.ok_inj run; rfl)

/-- `sync_link_due` keeps IP. -/
theorem sync_link_due_ip {s s' : Stack R MB} (run : Stack.sync_link_due s = ok s') : s'.ip = s.ip := by
  rw [StackEffect.sync_link_due_eq] at run
  split at run <;> (cases Library.ok_inj run; rfl)

end NetConfigured
