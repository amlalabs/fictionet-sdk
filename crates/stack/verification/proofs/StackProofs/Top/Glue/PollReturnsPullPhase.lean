import StackProofs.Top.Glue.PollReturnsMaintenance
import StackProofs.Top.Glue.PollReturnsSteps
import StackProofs.Effect.Stack.ConfigGen

/-! # The pull phase of a poll returns

Link's notices go to IP and are told to the sockets, both transports give up their reports, and the
sockets take IP's addresses when they changed. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {m : PublicModel p}

private theorem sockets_told (lookups : FailedLookupReturns p) :
    UpperTold (socketUpper p.tcp p.udp) (PollTables p m) where
  unblocked tables := tables.unblocked
  failed now hop named tables := lookups now hop named tables

theorem PublicReached.pull_phase_returns (reached : PublicReached p before m) (lookups : FailedLookupReturns p)
    (reports : ReportsPullReturns p) (addresses : AddressesSet p) :
    ∃ quiet next set, iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp before.ifaceState before.sockets = ok (quiet, next, set) := by
  obtain ⟨changed, after, set, pulled, tables⟩ := reached.maintenance_now_returns (sockets_told lookups)
    (fun now tables => reports now tables) reached.pollTables
  have ran : Stack.poll_maintenance_now p.link.mem p.ip.mem (sockets.SocketSet.Insts.Fictionet_stackUpper p.tcp p.udp)
      before.ifaceState.stack before.sockets = ok (changed, after, set) := pulled
  obtain ⟨needs, asks⟩ := needs_config_sync_returns set.config_gen after.config_gen
  obtain ⟨_, syncs, _⟩ := tables.sync_sockets_slow addresses { before.ifaceState with stack := after }
  unfold iface.InterfaceOf.pull_phase
  simp only [StackEffect.config_gen_eq]
  simp only [ran, Std.bind_ok, uncurry_apply_pair, asks, syncs]
  split
  · split <;> exact ⟨_, _, _, rfl⟩
  · exact ⟨_, _, _, rfl⟩

#print axioms PublicReached.pull_phase_returns

end StackGlue.Poll
