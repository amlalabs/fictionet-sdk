import StackProofs.Top.Glue.PollNativeOwedUnreachableNotice
import FictionetStack.Groups.Upper_unblocked_default
import StackProofs.Effect.Stack.DrainLinkUpLoop
import StackProofs.Effect.Stack.SyncLinkDue
import StackProofs.Top.Glue.ClockedSockets
import StackProofs.Top.Glue.PollPublicPollEquations

/-! Ordered native Link-to-IP notices of a literal stack pull. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect (DrainLink DrainRun StackIp linkPull takeResolutionFailure)
open StackEffect.Tx (ipMem)
open IpLayerQueue

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {U : Type}

/-- One native notice and both IP states returned by its two calls. -/
structure NativeIpNotice (R MB : Usize) where
  before : StackIp R MB
  record : fictionet_interface_packets.ToIp (Slice U8)
  delivered : StackIp R MB
  failure : Option U64
  after : StackIp R MB

/-- The ordered IP projection of this exact drain run. Link-only progress
changes no IP state. A notice records the delivered IP before the native
failure-token read as well as the endpoint from which the next step runs. -/
inductive NativeDrainNotices (upperInst : Upper U) (clock : U64) :
    {link : DrainLink} → {ip : StackIp R MB} → {upper : U} →
    {out : DrainLink × StackIp R MB × U} →
    DrainRun upperInst clock link ip upper out → List (NativeIpNotice R MB) → Prop
  | stop {l l' : DrainLink} {ip : StackIp R MB} {u : U}
      (pull : linkPull l clock = ok (.Nothing, l')) :
      NativeDrainNotices upperInst clock (DrainRun.stop pull : DrainRun upperInst clock l ip u (l', ip, u)) []
  | taken {l l' : DrainLink} {ip : StackIp R MB} {u u' : U} {out : DrainLink × StackIp R MB × U}
      (pull : linkPull l clock = ok (.Taken, l')) (told : upperInst.unblocked u = ok u')
      {rest : DrainRun upperInst clock l' ip u' out} {records : List (NativeIpNotice R MB)}
      (tail : NativeDrainNotices upperInst clock rest records) :
      NativeDrainNotices upperInst clock (.taken pull told rest) records
  | up {l l' : DrainLink} {before delivered after : StackIp R MB} {u informed ready : U}
      {out : DrainLink × StackIp R MB × U} {failure : Option U64}
      {record : fictionet_interface_packets.ToIp (Slice U8)}
      (pull : linkPull l clock = ok (.Up record, l'))
      (took : deliver_link_up_notice before clock record = ok (true, delivered))
      (read : takeResolutionFailure delivered = ok (failure, after))
      (report : (match (generalizing := false) failure with
        | none => ok u
        | some token => upperInst.failed_v6 u clock token) = ok informed)
      (unblock : upperInst.unblocked informed = ok ready)
      {rest : DrainRun upperInst clock l' after ready out} {records : List (NativeIpNotice R MB)}
      (tail : NativeDrainNotices upperInst clock rest records) :
      NativeDrainNotices upperInst clock (.up pull took read report unblock rest)
        (⟨before, record, delivered, failure, after⟩ :: records)

theorem native_drain_notices {upperInst : Upper U} {clock : U64}
    {link : DrainLink} {ip : StackIp R MB} {upper : U} {out : DrainLink × StackIp R MB × U}
    (run : DrainRun upperInst clock link ip upper out) :
    ∃ records, NativeDrainNotices upperInst clock run records := by
  induction run with
  | stop pull => exact ⟨[], .stop pull⟩
  | taken pull told _ ih =>
    obtain ⟨_, tail⟩ := ih
    exact ⟨_, .taken pull told tail⟩
  | up pull took read report unblock _ ih =>
    obtain ⟨_, tail⟩ := ih
    exact ⟨_, .up pull took read report unblock tail⟩

/-- An index into the ordered projection selects the actual notice calls
at that position in the given drain. -/
theorem NativeDrainNotices.read_at {upperInst : Upper U} {clock : U64}
    {link : DrainLink} {ip : StackIp R MB} {upper : U} {out : DrainLink × StackIp R MB × U}
    {run : DrainRun upperInst clock link ip upper out} {records : List (NativeIpNotice R MB)}
    (ordered : NativeDrainNotices upperInst clock run records)
    {index : Nat} {notice : NativeIpNotice R MB} (selected : records[index]? = some notice) :
    deliver_link_up_notice notice.before clock notice.record = ok (true, notice.delivered) ∧
      takeResolutionFailure notice.delivered = ok (notice.failure, notice.after) := by
  induction ordered generalizing index with
  | stop => simp at selected
  | taken _ _ _ ih => exact ih selected
  | up _ took read _ _ _ ih =>
    cases index with
    | zero =>
      have same := Option.some.inj selected
      cases same
      exact ⟨took, read⟩
    | succ _ => exact ih (by simpa only [List.getElem?_cons_succ] using selected)

/-- The exact position of a native unreachable notice selects the affected
owed IDs by their stored hop. Its real failure-token read returns the same
filtered queue after clearing the slot. -/
theorem NativeDrainNotices.unreachable_at {upperInst : Upper U} {clock : U64}
    {link : DrainLink} {ip : StackIp R MB} {upper : U} {out : DrainLink × StackIp R MB × U}
    {run : DrainRun upperInst clock link ip upper out} {records : List (NativeIpNotice R MB)}
    (ordered : NativeDrainNotices upperInst clock run records)
    {index : Nat} {step : NativeIpNotice R MB} (selected : records[index]? = some step)
    {notice : fictionet_interface_packets.AddressUnreachable (Slice U8)}
    (isUnreachable : step.record = .Unreachable notice)
    {Entry : Type} (frameOf : Entry → StackBoundary.Frame) {pending : List Entry}
    (owed : Owes (ipMem R MB) step.before.host.icmp (pending.map frameOf)) :
    NativeOwedUnreachableNotice step.before step.delivered notice ∧
      step.failure = (if nativeUnreachableToken step.before.failed_v6 notice = 0#u64 then none
        else some (nativeUnreachableToken step.before.failed_v6 notice)) ∧
      step.after = { step.delivered with failed_v6 := 0#u64 } ∧
      Owes (ipMem R MB) step.after.host.icmp
        ((pending.filter fun entry => IpLayerDropTo.Keep notice.next_hop (frameOf entry)).map frameOf) := by
  obtain ⟨delivered, read⟩ := ordered.read_at selected
  rw [isUnreachable] at delivered
  have exactNotice := (native_link_unreachable_notice delivered).2
  obtain ⟨token, afterRead⟩ := exactNotice.take_resolution_failure read
  have filtered := (exactNotice.filter_pending frameOf owed).1
  exact ⟨exactNotice, token, afterRead, by rw [afterRead]; exact filtered⟩

/-- The actual lower side of a successful Stack.pull. Its clock comes from
the input stack and the final upper pull is outside this receipt. -/
inductive NativeStackPullLower (upperInst : Upper U) (before : Stack R MB) (upper : U) :
    Bool → Stack R MB → U → List (NativeIpNotice R MB) → Prop
  | skipped : NativeStackPullLower upperInst before upper false before upper []
  | drained {after : Stack R MB} {ready : U} {link : DrainLink} {ip : StackIp R MB}
      {records : List (NativeIpNotice R MB)}
      (run : DrainRun upperInst before.last_now before.link before.ip upper (link, ip, ready))
      (ordered : NativeDrainNotices upperInst before.last_now run records)
      (sync : Stack.sync_link_due { before with link, ip } = ok after) :
      NativeStackPullLower upperInst before upper true after ready records

/-- A returned Stack.pull has its actual guard, ordered lower notice
receipts, and final upper callback at the same unchanged poll clock. -/
theorem native_stack_pull_notices {upperInst : Upper U}
    {before after : Stack R MB} {upper upper' : U} {linked : Bool}
    (ran : Stack.pull upperInst before upper = ok (linked, after, upper')) :
    ∃ ready records,
      linked = ((before.link.owed_up_len > 0#usize) || (before.last_now >= before.link_due)) ∧
      after.last_now = before.last_now ∧
      NativeStackPullLower upperInst before upper linked after ready records ∧
      upperInst.pull ready after.last_now = ok upper' := by
  unfold Stack.pull at ran
  obtain ⟨⟨staged, ready⟩, lower, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  obtain ⟨finalUpper, pulled, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨rfl, returned⟩ := Library.ok_pair_inj ran
  obtain ⟨stageToAfter, upperToAfter⟩ := Prod.mk.inj returned
  subst after upper'
  split at lower
  · rename_i on
    unfold Stack.drain_link_up at lower
    obtain ⟨⟨link, ip, next⟩, loop, lower⟩ := Library.bind_ok_inv lower
    simp only [uncurry_apply_pair] at lower
    obtain ⟨synced, sync, lower⟩ := Library.bind_ok_inv lower
    obtain ⟨syncResult, upperResult⟩ := Library.ok_pair_inj lower
    rw [syncResult] at sync
    rw [upperResult] at loop
    have sameClock : staged.last_now = before.last_now := by
      have native := sync
      rw [StackEffect.sync_link_due_eq] at native
      split at native <;> (cases Library.ok_inj native; rfl)
    have run := (StackEffect.drain_link_up_loop_iff upperInst before.link before.ip upper
      before.last_now (link, ip, ready)).mp loop
    obtain ⟨records, ordered⟩ := native_drain_notices run
    exact ⟨ready, records, rfl, sameClock, on.symm ▸ .drained run ordered sync, pulled⟩
  · rename_i off
    obtain ⟨stageResult, upperResult⟩ := Library.ok_pair_inj lower
    subst staged ready
    have skipped := Bool.eq_false_iff.mpr off
    exact ⟨upper, [], rfl, rfl, skipped.symm ▸ .skipped, pulled⟩

/-- The maintenance sync follows the exact returned stack pull, including
the literal upper callback and ordered Link notices selected by that pull. -/
theorem native_stack_maintenance_notices {upperInst : Upper U}
    {before after : Stack R MB} {upper upper' : U} {changed : Bool}
    (ran : Stack.poll_maintenance_now upperInst before upper = ok (changed, after, upper')) :
    ∃ (linked : Bool) (pulled : Stack R MB) (ready : U) (records : List (NativeIpNotice R MB)),
      linked = ((before.link.owed_up_len > 0#usize) || (before.last_now >= before.link_due)) ∧
      pulled.last_now = before.last_now ∧
      NativeStackPullLower upperInst before upper linked pulled ready records ∧
      upperInst.pull ready pulled.last_now = ok upper' ∧ Stack.sync6 pulled = ok (changed, after) := by
  unfold Stack.poll_maintenance_now at ran
  obtain ⟨⟨linked, pulled, upperDone⟩, pull, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  obtain ⟨⟨synced, returned⟩, sync, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨rfl, final⟩ := Library.ok_pair_inj ran
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj final
  obtain ⟨ready, records, guard, clock, lower, lastPull⟩ := native_stack_pull_notices pull
  exact ⟨linked, pulled, ready, records, guard, clock, lower, lastPull, sync⟩

/-- The public interface maintenance entry first advances time and, when
pending, runs routes_due. Its exact returned pull starts from that selected
interface. SocketSet pulls use native_stack_pull_notices with their own
upper implementation. The socket set comes back as `sync_sockets` leaves it at the returned
interface, with its TCP clock at the stack's after the clock move. -/
theorem native_interface_maintenance_notices {TM UM TE UE B G C O UU P Rows Addr : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE UU P Rows Addr}
    {before after : iface.InterfaceOf R MB} {timestamp : time.Instant}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE UU P Rows Addr}
    (ran : iface.InterfaceOf.poll_maintenance tcp udp before timestamp ss = ok (after, ss')) :
    ∃ (eff : time.Instant) (advanced configured : iface.InterfaceOf R MB)
      (linked changed : Bool) (pulled : Stack R MB) (records : List (NativeIpNotice R MB)),
      iface.InterfaceOf.advance_time before timestamp = ok (eff, advanced) ∧
      (if advanced.changed then iface.InterfaceOf.routes_due advanced else ok advanced) = ok configured ∧
      NativeStackPullLower NoTransports.Insts.Fictionet_stackUpper configured.stack () linked pulled () records ∧
      Stack.sync6 pulled = ok (changed, after.stack) ∧
      after = { configured with stack := after.stack } ∧
      iface.InterfaceOf.sync_sockets tcp udp after (clockedSockets ss advanced.stack.last_now) = ok ss' := by
  rw [poll_maintenance_eq] at ran
  obtain ⟨⟨eff, advanced⟩, timeRun, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  obtain ⟨configured, routes, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨changed, out, upper⟩, maintenance, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  obtain ⟨_, told, ran⟩ := Library.bind_ok_inv ran
  cases upper
  cases Library.ok_inj ran
  obtain ⟨linked, pulled, ready, records, _, _, lower, _, sync⟩ :=
    native_stack_maintenance_notices maintenance
  cases ready
  exact ⟨eff, advanced, configured, linked, changed, pulled, records,
    timeRun, routes, lower, sync, rfl, told⟩

#print axioms native_drain_notices
#print axioms NativeDrainNotices.read_at
#print axioms NativeDrainNotices.unreachable_at
#print axioms native_stack_pull_notices
#print axioms native_stack_maintenance_notices
#print axioms native_interface_maintenance_notices

end StackGlue.Poll
