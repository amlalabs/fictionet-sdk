import StackProofs.Effect.Stack.DrainNotice
import StackProofs.Effect.Stack.DrainLinkUpLoop
import StackProofs.Effect.Tx.Memory
import StackProofs.Lemmas.Driven.IpMemory
import IpLayer.Lemmas.DropTo

/-! The native hop removal and failure token from an unreachable Link notice. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_packets IpLayerQueue
open StackEffect (StackIp takeResolutionFailure)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Only an IPv6 notice writes a resolution token. An IPv4 notice keeps
whatever token was already in the native IP failure slot. -/
def nativeUnreachableToken (old : U64) (notice : AddressUnreachable (Slice U8)) : U64 :=
  match notice.next_hop with
  | .V4 _ => old
  | .V6 _ => notice.resolution

structure NativeOwedUnreachableNotice (before delivered : StackIp R MB)
    (notice : AddressUnreachable (Slice U8)) : Prop where
  calls : ∃ dropped,
    Ip.unreachable (ipMem R MB) before notice.next_hop notice.resolution = ok dropped ∧
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress
      (ipMem R MB) dropped = ok delivered
  drop : icmp.Icmp.drop_to (ipMem R MB) before.host.icmp notice.next_hop = ok delivered.host.icmp
  host : delivered.host = { before.host with icmp := delivered.host.icmp }
  reassembly : delivered.reasm = before.reasm
  token : delivered.failed_v6 = nativeUnreachableToken before.failed_v6 notice

/-- The received unreachable notice is always taken by IP. Its literal
native drop and lower-progress callbacks determine the reached state. -/
theorem native_link_unreachable_notice {before delivered : StackIp R MB} {now : U64}
    {notice : AddressUnreachable (Slice U8)} {taken : Bool}
    (run : deliver_link_up_notice before now (.Unreachable notice) = ok (taken, delivered)) :
    taken = true ∧ NativeOwedUnreachableNotice before delivered notice := by
  rw [StackDifftest.deliver_unreachable_eq] at run
  obtain ⟨dropped, unreachable, run⟩ := Library.bind_ok_inv run
  obtain ⟨reached, progress, run⟩ := Library.bind_ok_inv run
  obtain ⟨answer, rfl⟩ := Library.ok_pair_inj run
  have nativeDrop : ∃ ring, icmp.Icmp.drop_to (ipMem R MB) before.host.icmp notice.next_hop = ok ring ∧
      dropped = { before with
        host := { before.host with icmp := ring }
        failed_v6 := nativeUnreachableToken before.failed_v6 notice } := by
    have call := unreachable
    unfold Ip.unreachable at call
    obtain ⟨ring, drop, call⟩ := Library.bind_ok_inv call
    refine ⟨ring, drop, ?_⟩
    unfold nativeUnreachableToken
    cases hop : notice.next_hop <;> rw [hop, Std.bind_ok] at call <;>
      exact (Library.ok_inj call).symm
  obtain ⟨ring, drop, shape⟩ := nativeDrop
  have preservation :
      icmp.Icmp.drop_to (ipMem R MB) before.host.icmp notice.next_hop = ok reached.host.icmp ∧
      reached.host = { before.host with icmp := reached.host.icmp } ∧
      reached.reasm = before.reasm ∧ reached.failed_v6 = nativeUnreachableToken before.failed_v6 notice := by
    rcases IpEffect.ip_lower_progress_effect (ipMem R MB) dropped with kept | clear
    · have same := Library.ok_inj (progress.symm.trans kept)
      subst reached
      subst dropped
      exact ⟨drop, rfl, rfl, rfl⟩
    · have same := Library.ok_inj (progress.symm.trans clear)
      subst reached
      subst dropped
      exact ⟨drop, rfl, rfl, rfl⟩
  exact ⟨answer.symm, ⟨⟨dropped, unreachable, progress⟩, preservation.1,
    preservation.2.1, preservation.2.2.1, preservation.2.2.2⟩⟩

/-- Read the literal failure slot after delivering the same notice. Zero is
the native absent token and the read always clears the slot. -/
theorem NativeOwedUnreachableNotice.take_resolution_failure
    {before delivered after : StackIp R MB} {notice : AddressUnreachable (Slice U8)} {failure : Option U64}
    (receipt : NativeOwedUnreachableNotice before delivered notice)
    (read : takeResolutionFailure delivered = ok (failure, after)) :
    failure = (if nativeUnreachableToken before.failed_v6 notice = 0#u64
      then none else some (nativeUnreachableToken before.failed_v6 notice)) ∧
      after = { delivered with failed_v6 := 0#u64 } := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.take_failed_v6
    (ipMem R MB) delivered = ok (failure, after) at read
  rw [IpEffect.ip_take_failed_v6_effect, receipt.token] at read
  obtain ⟨failure, state⟩ := Library.ok_pair_inj read
  exact ⟨failure.symm, state.symm⟩

private theorem stackOwed_drop_count {before : StackIp R MB} {frames : List StackBoundary.Frame}
    (owed : Owes (ipMem R MB) before.host.icmp frames) :
    before.host.icmp.count.val + before.host.icmp.count.val ≤ Usize.max := by
  obtain ⟨messages, _, arenas⟩ := owed.slices
  have reads : ok before.host.icmp.queue.to_slice = ok messages := arenas.queue_ref
  cases Library.ok_inj reads
  have size : before.host.icmp.queue.to_slice.length = 4 := by
    simp [Slice.length]
  have room := arenas.message_room
  rw [size] at room
  have fits : (8#usize : Usize).val ≤ Usize.max := by scalar_tac
  change 8 ≤ Usize.max at fits
  omega

/-- The actual native drop keeps exactly the original entries whose stored
hop differs. Filtering the entries retains IDs, bytes, hops, and FIFO order,
even if two entries carry identical frames. -/
theorem NativeOwedUnreachableNotice.filter_pending {Entry : Type} (frameOf : Entry → StackBoundary.Frame)
    {before delivered : StackIp R MB} {notice : AddressUnreachable (Slice U8)} {pending : List Entry}
    (receipt : NativeOwedUnreachableNotice before delivered notice)
    (owed : Owes (ipMem R MB) before.host.icmp (pending.map frameOf)) :
    let survivors := pending.filter (fun entry => IpLayerDropTo.Keep notice.next_hop (frameOf entry))
    Owes (ipMem R MB) delivered.host.icmp (survivors.map frameOf) ∧
      delivered.host.icmp.count = before.host.icmp.count ∧
      delivered.host.icmp.size = before.host.icmp.size := by
  intro survivors
  obtain ⟨ring, dropped⟩ := IpLayerDropTo.drop_to_spec (ipMem R MB) StackDriven.ipMem_laws before.host.icmp
    (pending.map frameOf) notice.next_hop owed (stackOwed_drop_count owed)
  have same := Library.ok_inj (receipt.drop.symm.trans dropped.run)
  rw [same]
  have kept : survivors.map frameOf = (pending.map frameOf).filter (IpLayerDropTo.Keep notice.next_hop) := by
    simp only [survivors, List.filter_map]
    rfl
  exact ⟨kept.symm ▸ dropped.owes, dropped.count_eq, dropped.size_eq⟩

#print axioms native_link_unreachable_notice
#print axioms NativeOwedUnreachableNotice.take_resolution_failure
#print axioms NativeOwedUnreachableNotice.filter_pending

end StackGlue.Poll
