import CallTime
import FictionetLayerIp.Groups.Ip_ready
import IpLayer.Effect.Ip.Deferred
import IpLayer.Effect.PathMtuClock
import IpLayer.Lemmas.Host.IsDirect4Loop
import IpLayer.Step.Prepare
import IpLayer.Top.Join.Retries
import Library

/-! # Whether IP has a message to send now: `Ip::ready`

`ready` tells whether a message is owed that waits for nothing: the first one is not held by a retry for its next hop,
and it was not put off at the clock of the call, the later of the time given and the one of IP. After a `prepare` that
offers nothing, and after `deferred_for` with a retry that is not over, no message is ready. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerExpire Machines

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {s done : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

/-- No message is ready exactly when none is owed or the first waits. -/
theorem not_ready_iff {front} (read : icmp.Icmp.front mem s.host.icmp = ok front) :
    Ip.ready mem s now = ok false ↔ ∀ unit, front = some unit → FrontWaits s now unit := by
  unfold Ip.ready FrontWaits
  rw [read, bind_ok]
  cases front with
  | none => simp
  | some unit =>
    have value := core.cmp.impls.OrdU64.max_val (callNow now) s.host.now
    simp only [call_time_eq, lift, bind_ok, Option.some.injEq, forall_eq', ← value]
    cases s.retry with
    | none => simp [UScalar.eq_equiv]
    | some held =>
      obtain ⟨hop, retry⟩ := held
      simp only [Std.uncurry_apply_pair, IpLayerDropTo.same_hop_spec, bind_ok, decide_eq_true_eq, RetryPending, ← value]
      by_cases same : IpLayerWire.addrOf hop = IpLayerWire.addrOf unit.requested.next_hop
      · cases retry <;> simp [same]
      · simp [same]

/-- `ready` answers where the first message can be read. -/
theorem ready_runs {front} (read : icmp.Icmp.front mem s.host.icmp = ok front) : ∃ b, Ip.ready mem s now = ok b := by
  unfold Ip.ready
  rw [read, bind_ok, call_time_eq]
  cases front with
  | none => exact ⟨_, rfl⟩
  | some unit =>
    simp only [lift, bind_ok]
    cases s.retry with
    | none => exact ⟨_, rfl⟩
    | some held =>
      obtain ⟨hop, retry⟩ := held
      simp only [Std.uncurry_apply_pair, IpLayerDropTo.same_hop_spec, bind_ok]
      cases retry <;> dsimp only <;> repeat' split
      all_goals exact ⟨_, rfl⟩

/-- When no message is ready, none is owed or the first waits. -/
theorem of_not_ready (quiet : Ip.ready mem s now = ok false) :
    ∃ front, icmp.Icmp.front mem s.host.icmp = ok front ∧ ∀ unit, front = some unit → FrontWaits s now unit := by
  obtain ⟨front, read, -⟩ := Library.bind_ok_inv (by unfold Ip.ready at quiet; exact quiet)
  exact ⟨front, read, (not_ready_iff read).mp quiet⟩

theorem not_ready_empty (empty : s.host.icmp.len = 0#usize) : Ip.ready mem s now = ok false :=
  (not_ready_iff (front := none) (by unfold icmp.Icmp.front; rw [ite_eq_left empty])).mpr nofun

/-- When `prepare` offers nothing, no owed message can be sent at that time. -/
theorem prepare_none_not_ready
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem s now = ok (none, done)) :
    Ip.ready mem done now = ok false := by
  obtain ⟨_, read, waits⟩ := ip_prepare_none run
  exact (not_ready_iff read).mpr waits

/-- A message put off to a later time cannot be sent now. -/
theorem deferred_for_not_ready {retry : fictionet_core.layer.Retry}
    (later : ∀ target, retry = .At target → max (callNow now).val s.host.now.val < target.val)
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for mem s now retry = ok done) :
    Ip.ready mem done now = ok false := by
  obtain ⟨_, _, put, read, rfl⟩ := ip_deferred_for_effect run
  obtain ⟨_, ran, -⟩ := ip_deferred_effect mem s now
  cases Library.ok_inj (put.symm.trans ran)
  refine (not_ready_iff (by exact read)).mpr ?_
  rintro unit rfl
  refine ⟨rfl, ?_⟩
  cases retry with
  | At target => exact later target rfl
  | OnLowerProgress => trivial

/-- The clock of the learned path sizes keeps the owed messages. -/
theorem path_mtu_clock_keeps_icmp {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host done : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    (run : Host.path_mtu_clock mem host now = ok done) : done.icmp = host.icmp := by
  rw [IpLayerPmtu.path_mtu_clock_eq] at run
  split at run
  · obtain ⟨⟨_, _⟩, ticked, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    cases Library.ok_inj ((IpLayerHost.host_tick_spec mem host now).symm.trans ticked)
    rfl
  · cases Library.ok_inj run; rfl

#print axioms prepare_none_not_ready
#print axioms deferred_for_not_ready
#print axioms path_mtu_clock_keeps_icmp

end IpEffect
