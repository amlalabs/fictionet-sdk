import StackProofs.Top.Glue.PollPublicUdpCheckedBindSync
import StackProofs.Top.Glue.PollStackConfigGen
import StackProofs.Top.Glue.PollUdpColdWildcardPublicPrefixSources
import StackProofs.Top.Glue.WaitsKept
import StackProofs.Effect.Iface.RoutesDue

/-! # From one public call into the next poll

`WaitsStand Waits a ss`: what holds between two public calls. The sockets are in step with the stack, or have taken no
configuration yet. A poll sets the clock and the routes first (`WaitsIntake.entered`). At a later clock a transport may have
less to say, and routes that IP takes are told to the sockets next. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {Before Waits : stackOn! p.link p.ip → p.Sockets → Prop}

structure WaitsStand (Waits : stackOn! p.link p.ip → p.Sockets → Prop) (a : stackOn! p.link p.ip) (ss : p.Sockets) : Prop where
  marked : StackConfigGenMarked a.config_gen
  waits : Waits a ss
  inStep : facade.needs_config_sync ss.config_gen a.config_gen = ok false ∨
    ss.config_gen &&& ~~~9223372036854775808#u64 = 0#u64

namespace WaitsStand

variable {a b : stackOn! p.link p.ip} {ss after : p.Sockets} (stands : WaitsStand Waits a ss)

include stands

theorem same : WaitsEntered Waits a ss := ⟨stands.marked, ⟨a, stands.waits⟩, .inl stands.waits⟩

/-- The stack does something untold, and counts no new configuration. -/
theorem untold (kept : WaitsCarried p Waits) (untold : Untold a b) (count : b.config_gen = a.config_gen) :
    WaitsStand Waits b ss :=
  ⟨count ▸ stands.marked, kept.untold stands.waits untold, count ▸ stands.inStep⟩

/-- A call on the sockets keeps their count. -/
theorem sockets (waits : Waits a after)
    (count : after.config_gen &&& ~~~9223372036854775808#u64 = ss.config_gen &&& ~~~9223372036854775808#u64) :
    WaitsStand Waits a after :=
  ⟨stands.marked, waits, stands.inStep.imp (needs_config_sync_of_count · count) count.trans⟩

/-- The stack counted a new configuration: the sockets take it next. -/
theorem counted (marked : StackConfigGenMarked b.config_gen) (changed : b.config_gen ≠ a.config_gen) :
    WaitsEntered Waits b ss :=
  ⟨marked, ⟨a, stands.waits⟩, .inr (stands.inStep.elim (needs_config_sync_of_changed · changed)
    (cold_config_gen_needs_sync · marked |>.2.2))⟩

end WaitsStand

/-- `sync_sockets` tells the sockets, or they were in step. -/
theorem WaitsCarried.told_all (kept : WaitsCarried p Waits) {s : p.Iface} {ss told : p.Sockets}
    (entered : WaitsEntered Waits s.stack ss) (run : iface.InterfaceOf.sync_sockets p.link.mem p.ip.mem p.tcp p.udp s ss = ok told) :
    WaitsInStep Waits s.stack told := by
  obtain ⟨needs, test, run⟩ := public_sync_sockets_of_run run
  cases needs with
  | false =>
    cases Library.ok_inj run
    exact ⟨⟨entered.marked, test⟩, entered.now_.resolve_right fun needs => nomatch Library.ok_inj (test.symm.trans needs)⟩
  | true =>
    have ⟨_, waits⟩ := entered.held
    exact ⟨.sync entered.marked run, kept.sync waits run _⟩

theorem WaitsInStep.stand {a : stackOn! p.link p.ip} {ss : p.Sockets} (held : WaitsInStep Waits a ss) : WaitsStand Waits a ss :=
  ⟨held.marked, held.waits, .inl held.has⟩

/-- The sockets are given the time of the stack. -/
theorem WaitsEntered.clocked (kept : WaitsIntake p Before Waits) {a : stackOn! p.link p.ip} {ss : p.Sockets} {now micros : U64}
    (entered : WaitsEntered Waits a ss) : WaitsEntered Before a (clockedSockets ss now micros) :=
  have clocked {b} (waits : Waits b ss) := kept.first.clock (now := now) (micros := micros) (kept.before waits)
  ⟨entered.marked, entered.held.imp fun _ => clocked, entered.now_.imp_left clocked⟩

/-- **The clock and the routes are set.** -/
theorem WaitsIntake.entered (kept : WaitsIntake p Before Waits) {s timed cfg : p.Iface} {ss : p.Sockets}
    {timestamp eff : fictionet_core.Time} (stands : WaitsStand Waits s.stack ss) (ready : LowerStackReady s.stack)
    (later : ∀ t : U64, s.stack.last_now.val < t.val → Before { s.stack with last_now := t } ss)
    (advance : iface.InterfaceOf.advance_time p.link.mem p.ip.mem s timestamp = ok (eff, timed))
    (routes : (if timed.changed then iface.InterfaceOf.routes_due p.link.mem p.ip.mem timed else ok timed) = ok cfg) :
    WaitsEntered Before cfg.stack (clockedSockets ss timed.stack.last_now timed.clockMicros) := by
  have frame := iface_advance_time_stack advance
  have count : timed.stack.config_gen = s.stack.config_gen := congrArg (·.config_gen) frame
  have waits : Before timed.stack (clockedSockets ss timed.stack.last_now timed.clockMicros) := by
    refine kept.first.clock ?_
    rcases (advance_time_keeps_ready advance ready).2.1.eq_or_lt with same | less
    · exact kept.first.untold (kept.before stands.waits) (.copy (congrArg (·.link) frame) (congrArg (·.ip) frame)
        (UScalar.eq_of_val_eq same.symm) (congrArg (·.lookups) frame))
    · exact frame ▸ later _ less
  have still : WaitsEntered Before timed.stack (clockedSockets ss timed.stack.last_now timed.clockMicros) :=
    ⟨count ▸ stands.marked, ⟨_, waits⟩, .inl waits⟩
  split at routes
  · rw [StackEffect.routes_due_eq] at routes
    obtain ⟨⟨applied, _⟩, configured, routes⟩ := Library.bind_ok_inv routes
    cases Library.ok_inj routes
    cases applied with
    | false => rw [(stack_configure_native_refused configured).1]; exact still
    | true =>
      have marked := stack_configure_preserves_config_gen_marked still.marked configured
      have counted := WaitsStand.counted (Waits := Before) ⟨stands.marked, kept.before stands.waits, stands.inStep⟩ marked
        (count ▸ stack_configure_config_gen_changes configured)
      exact ⟨marked, ⟨_, waits⟩, counted.now_.imp_left kept.first.clock⟩
  · cases Library.ok_inj routes; exact still

#print axioms WaitsIntake.entered

end StackGlue.Poll
