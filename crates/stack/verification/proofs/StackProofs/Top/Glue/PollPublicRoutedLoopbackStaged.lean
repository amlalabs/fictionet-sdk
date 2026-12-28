import StackProofs.Top.Glue.PollPublicRoutedNonemptyExampleSetup
import StackProofs.Top.Glue.PollReceivePrep
import StackProofs.Top.Glue.PollNativeIpv4RouteOrderSpec
import StackProofs.Top.Glue.PollConfiguredPublicApplications
import StackProofs.Effect.Stack.IsIpMedium
import StackProofs.Effect.Time.TotalMicros
import StackProofs.Lemmas.StandardMessages

/-! # Routed bare-IP loopback: the set_addressing path

`InterfaceOf.set_addressing` on the freshly built loopback interface stages
the routed addressing and marks the interface changed; the stack is untouched.
The next actual `InterfaceOf.poll` commits it at `routes_due`, which runs the
same `Stack.configure` call as `InterfaceOf.configure` and returns the same
interface. From then on the poll is the configured interface's poll, for every
device state and socket set. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (standardMessages)

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

/-- Staged by `set_addressing` and committed by the poll's `routes_due`, the
routed addressing yields the configured interface, and the staged interface's
poll is the configured interface's poll. -/
theorem routed_loopback_set_addressing_poll (r0 r1 : routes.Route4)
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (stamp : time.Instant) :
    ∃ (fresh staged configured : iface.InterfaceOf R0 MB0),
      iface.InterfaceOf.new R0 MB0 bareIpLoopbackDevice none sources ports ipv4Ids ⟨[], none⟩ stamp =
        ok (some fresh, ⟨[], none⟩) ∧
      iface.InterfaceOf.set_addressing fresh (routedLoopbackAddressing r0 r1) = ok staged ∧
      staged.changed = true ∧ staged.stack = fresh.stack ∧
      staged.cx.addressing = routedLoopbackAddressing r0 r1 ∧
      iface.InterfaceOf.routes_due staged = ok configured ∧
      iface.InterfaceOf.configure fresh (routedLoopbackAddressing r0 r1) = ok (true, configured) ∧
      RoutedLoopbackReady r0 r1 configured.stack ∧ configured.now = stamp ∧ configured.changed = false ∧
      ∀ (dev : BareIpLoopbackState) (sockets : AppVecSockets),
        iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
            staged stamp dev sockets =
          iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
            configured stamp dev sockets := by
  obtain ⟨fresh, configured, make, configure, _, mtu, now, unchanged, ready⟩ :=
    routed_loopback_interface_configure r0 r1 sources ports ipv4Ids stamp
  let a := routedLoopbackAddressing r0 r1
  have run := configure
  unfold iface.InterfaceOf.configure at run
  obtain ⟨⟨accepted, st⟩, stackRun, rest⟩ := Library.bind_ok_inv run
  cases accepted
  · simp at rest
  have shape : ok (true, ({ fresh with cx := { fresh.cx with addressing := a }, changed := false, stack := st } :
      iface.InterfaceOf R0 MB0)) = ok (true, configured) := by
    rw [← rest]
    rfl
  have configuredEq : configured =
      { fresh with cx := { fresh.cx with addressing := a }, changed := false, stack := st } :=
    (congrArg Prod.snd (Library.ok_inj shape)).symm
  let staged : iface.InterfaceOf R0 MB0 := { fresh with cx := { fresh.cx with addressing := a }, changed := true }
  have staging : iface.InterfaceOf.set_addressing fresh a = ok staged := rfl
  have committed : iface.InterfaceOf.routes_due staged = ok configured := by
    unfold iface.InterfaceOf.routes_due
    change (do let (_, s) ← Stack.configure fresh.stack a.v4 a.n4 a.v6 a.n6 a.routing
               ok { staged with changed := false, stack := s }) = _
    exact thenOk stackRun (by rw [configuredEq])
  have freshMtu : fresh.cx.device_ip_mtu = 1500#u32 := by
    rw [configuredEq] at mtu
    exact mtu
  have freshMedium := (routed_loopback_fresh fresh sources ports ipv4Ids stamp make freshMtu).medium
  have freshNow : fresh.now = stamp := by
    rw [configuredEq] at now
    exact now
  have sameStack : staged.stack = fresh.stack := rfl
  have isIpStaged : Stack.is_ip_medium staged.stack = ok true := by
    simp only [StackEffect.is_ip_medium_eq]
    rw [sameStack, freshMedium]
  have isIpConfigured : Stack.is_ip_medium configured.stack = ok true := by
    simp only [StackEffect.is_ip_medium_eq]
    rw [ready.medium]
  have advanceStaged : iface.InterfaceOf.advance_time staged stamp = ok (stamp, staged) := by
    unfold iface.InterfaceOf.advance_time
    simp [staged, freshNow, StackTime.total_micros_eq]
  have advanceConfigured : iface.InterfaceOf.advance_time configured stamp = ok (stamp, configured) := by
    unfold iface.InterfaceOf.advance_time
    simp [now, StackTime.total_micros_eq]
  have clockEq : configured.stack.last_now = staged.stack.last_now := by
    rw [configuredEq]
    exact ((stack_configure_return_fields stackRun).2 rfl).2.1
  have microsEq : configured.clockMicros = staged.clockMicros :=
    congrArg (fun at_ : time.Instant => IScalar.hcast .U64 at_.micros) (now.trans freshNow.symm)
  refine ⟨fresh, staged, configured, make, staging, rfl, rfl, rfl, committed, configure, ready, now,
    unchanged, ?_⟩
  intro dev sockets
  unfold iface.InterfaceOf.poll
  rw [isIpStaged, isIpConfigured]
  simp only [Std.bind_ok, ↓reduceIte]
  rw [poll_medium_dispatch true bareIpLoopbackDevice vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
        staged staged configured stamp stamp dev sockets advanceStaged
        (by simp [staged, committed]),
      poll_medium_dispatch true bareIpLoopbackDevice vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
        configured configured configured stamp stamp dev sockets advanceConfigured
        (by simp [unchanged])]
  rw [clockEq, microsEq]

#print axioms routed_loopback_set_addressing_poll

end StackGlue.Poll
