import StackProofs.Top.Glue.PollNativeOwedUnreachableNotice
import StackProofs.Effect.Stack.DrainLinkUpLoop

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

#print axioms NativeDrainNotices.read_at
#print axioms NativeDrainNotices.unreachable_at

end StackGlue.Poll
