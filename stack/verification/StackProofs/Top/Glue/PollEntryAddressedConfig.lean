import FictionetStack.Groups.iface_InterfaceOf_set_addressing
import StackProofs.Top.Glue.ClockedSockets
import StackProofs.Top.Glue.PollUdpTransportChoice
import StackProofs.Top.Glue.PollTcpTransportChoice
import StackProofs.Top.Glue.PollTransportRows
import StackProofs.Top.Glue.PollEntryRoutesSpec
import StackProofs.Top.Glue.PollEntrySocketSyncReplay
import StackProofs.Top.Glue.PollLowerMatch
import StackProofs.Top.Glue.PollStateInvariant
import StackProofs.Effect.Stack.ConfigGen

/-! Entry replay under the same configuration and transport API as egress. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Input" => PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

theorem advance_time_keeps_context
    {before after : iface.InterfaceOf R MB} {timestamp effective : time.Instant}
    (run : iface.InterfaceOf.advance_time before timestamp = ok (effective, after)) :
    after.cx = before.cx := by
  unfold iface.InterfaceOf.advance_time at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · cases (Library.ok_pair_inj run).2
    rfl
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).2
    rfl

/-- A deferred addressing update records the requested context and clears the
pending change when applied. If native configuration refuses it, the installed
stack is preserved while the context still holds the request. -/
theorem set_addressing_routes_due_iff
    (before after : iface.InterfaceOf R MB) (addressing : iface.Addressing) :
    (do
      let pending ← iface.InterfaceOf.set_addressing before addressing
      iface.InterfaceOf.routes_due pending) = ok after ↔
    ∃ (applied : Bool) (stack : Stack R MB),
      Stack.configure before.stack addressing.v4 addressing.n4 addressing.v6 addressing.n6
        addressing.routing = ok (applied, stack) ∧
      after = { before with cx := { before.cx with addressing }, changed := false, stack } ∧
      (applied = false → stack = before.stack) := by
  simp only [iface.InterfaceOf.set_addressing, Std.bind_ok, iface.InterfaceOf.routes_due]
  constructor
  · intro run
    obtain ⟨⟨applied, stack⟩, configured, returned⟩ := Library.bind_ok_inv run
    exact ⟨applied, stack, configured, (Library.ok_inj returned).symm,
      (stack_configure_return_fields configured).1⟩
  · rintro ⟨applied, stack, configured, rfl, _⟩
    rw [configured, Std.bind_ok]
    rfl

theorem routes_due_keeps_context {before after : iface.InterfaceOf R MB}
    (run : iface.InterfaceOf.routes_due before = ok after) : after.cx = before.cx := by
  unfold iface.InterfaceOf.routes_due at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  rfl

/-- After the routes that came due, no setting is left to apply. -/
theorem due_routes_settle {timed configured : iface.InterfaceOf R MB}
    (run : (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok configured) :
    configured.changed = false := by
  split at run
  next =>
    unfold iface.InterfaceOf.routes_due at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    rfl
  next still => cases Library.ok_inj run; exact Bool.eq_false_iff.mpr still

private theorem set_acquiring4_fields {s : iface.InterfaceOf R MB} {stack : Stack R MB}
    {ss : Sockets} {control : Control} {active : Bool}
    (run : Stack.set_acquiring4 s.stack active = ok stack) :
    stack.last_now = s.stack.last_now ∧ stack.link = s.stack.link ∧ stack.link_due = s.stack.link_due := by
  obtain ⟨write, _⟩ := set_acquiring4_related s ss active
    (control := control) (joined := joinedView s ss control) rfl
  cases Library.ok_inj (run.symm.trans write)
  exact ⟨rfl, rfl, rfl⟩

#print axioms set_addressing_routes_due_iff

end StackGlue.Poll
