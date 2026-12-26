import StackProofs.Top.Glue.PollStackConfigGen
import StackProofs.Top.Glue.PollUdpColdWildcardPublicPrefixSources
import StackProofs.Top.Glue.WaitsKept

/-! # From one public call into the next poll

`WaitsStand Waits a ss`: what holds between two public calls. The sockets are in step with the stack, or have taken no
configuration yet. A poll sets the clock and the routes first (`WaitsKept.entered`). At a later clock a transport may have
less to say, and routes that IP takes are told to the sockets next. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {Before Waits : Stack p.R p.MB → p.Sockets → Prop}

structure WaitsStand (Waits : Stack p.R p.MB → p.Sockets → Prop) (a : Stack p.R p.MB) (ss : p.Sockets) : Prop where
  marked : StackConfigGenMarked a.config_gen
  waits : Waits a ss
  inStep : facade.needs_config_sync ss.config_gen a.config_gen = ok false ∨
    ss.config_gen &&& ~~~9223372036854775808#u64 = 0#u64

theorem WaitsInStep.stand {a : Stack p.R p.MB} {ss : p.Sockets} (held : WaitsInStep Waits a ss) : WaitsStand Waits a ss :=
  ⟨held.marked, held.waits, .inl held.has⟩

/-- **The clock and the routes are set.** -/
theorem WaitsKept.entered (kept : WaitsKept p Before Waits) {s timed cfg : p.Iface} {ss : p.Sockets}
    {timestamp eff : time.Instant} (stands : WaitsStand Waits s.stack ss) (ready : LowerStackReady s.stack)
    (later : ∀ b : Stack p.R p.MB, s.stack.last_now.val < b.last_now.val → Before b ss)
    (advance : iface.InterfaceOf.advance_time s timestamp = ok (eff, timed))
    (routes : (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok cfg) :
    WaitsEntered Before cfg.stack (clockedSockets ss timed.stack.last_now) := by
  have frame := iface_advance_time_stack advance
  have count : timed.stack.config_gen = s.stack.config_gen := congrArg (·.config_gen) frame
  have waits : Before timed.stack (clockedSockets ss timed.stack.last_now) := by
    refine kept.first.table ?_ rfl
    rcases (advance_time_keeps_ready advance ready).2.1.eq_or_lt with same | less
    · exact kept.first.untold (kept.before stands.waits) (.copy (congrArg (·.link) frame) (congrArg (·.ip) frame)
        (UScalar.eq_of_val_eq same.symm) (congrArg (·.lookups) frame))
    · exact later _ less
  have still : WaitsEntered Before timed.stack (clockedSockets ss timed.stack.last_now) :=
    ⟨count ▸ stands.marked, ⟨_, waits⟩, .inl waits⟩
  split at routes
  · unfold iface.InterfaceOf.routes_due at routes
    obtain ⟨⟨applied, _⟩, configured, routes⟩ := Library.bind_ok_inv routes
    cases Library.ok_inj routes
    cases applied with
    | false => rw [(stack_configure_native_refused configured).1]; exact still
    | true =>
      have marked := stack_configure_preserves_config_gen_marked still.marked configured
      exact ⟨marked, ⟨_, waits⟩, .inr (stands.inStep.elim
        (needs_config_sync_of_changed · (count ▸ stack_configure_config_gen_changes configured))
        (cold_config_gen_needs_sync · marked |>.2.2))⟩
  · cases Library.ok_inj routes; exact still

#print axioms WaitsKept.entered

end StackGlue.Poll
