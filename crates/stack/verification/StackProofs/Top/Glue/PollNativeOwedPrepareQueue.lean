import StackProofs.Top.Glue.PollNativeOwedPrepareExpire
import StackProofs.Top.Glue.PollNativeOwedSettle
import StackProofs.Lemmas.Driven.IpMemory

/-! The exact native owed queue before and after the preparation stages. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open StackEffect (StackIp)
open StackDifftest (StackHost)
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)
open IpLayerQueue

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Settlement either skips the empty ring or removes its exact too-large
prefix. The limit comes from the literal active PMTU6 slice. -/
inductive NativePrepareQueueSettle (clock : U64) (aged : StackHost R MB)
    (frames : List StackBoundary.Frame) : StackHost R MB → Nat → Prop
  | empty (zero : aged.icmp.len = 0#usize) : NativePrepareQueueSettle clock aged frames aged 0
  | checked {settled : StackHost R MB} {n : Nat} {raw active : Slice Pmtu6} {count : Usize}
      (call : Host.settle_owed (ipMem R MB) aged clock = ok settled)
      (bound : n ≤ frames.length)
      (countOf : count = if aged.has_pmtu6 then aged.path_mtu_entries.2 else 0#usize)
      (read : (ipMem R MB).coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref aged.pmtu6 = ok raw)
      (sliced : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6)
        raw { «end» := count } = ok active)
      (removed : ∀ packet ∈ frames.take n,
        NativeOwedTooBig active aged.payload_max.2 (core.cmp.impls.OrdU64.max clock aged.now)
          aged.config.path_mtu_expiry_ms.2 packet) :
      NativePrepareQueueSettle clock aged frames settled n

/-- Settlement writes the ring and the clock, and nothing else. -/
private theorem settle_preserves_frame {aged settled : StackHost R MB} {clock : U64}
    (ran : Host.settle_owed (ipMem R MB) aged clock = ok settled) :
    NativePrepareHostFrame { aged with icmp := settled.icmp } settled := by
  unfold Host.settle_owed at ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  iterate 3 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  split at ran
  · obtain ⟨⟨_, _⟩, tick, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    have frame := tick_preserves_frame tick
    exact ⟨rfl, frame.len4, frame.len6, frame.config, frame.payload, frame.clock⟩
  · cases Library.ok_inj ran
    exact ⟨rfl, rfl, rfl, rfl, rfl, id⟩

theorem native_prepare_settle_queue {aged settled : StackHost R MB} {clock : U64}
    {frames : List StackBoundary.Frame} (owed : Owes (ipMem R MB) aged.icmp frames)
    (ran : (if aged.icmp.len != 0#usize then Host.settle_owed (ipMem R MB) aged clock else ok aged) =
      ok settled) :
    ∃ removed, NativePrepareQueueSettle clock aged frames settled removed ∧
      Owes (ipMem R MB) settled.icmp (frames.drop removed) ∧
      NativePrepareHostFrame { aged with icmp := settled.icmp } settled := by
  by_cases active : (aged.icmp.len != 0#usize) = true
  · rw [ite_eq_left active] at ran
    obtain ⟨n, _, _, _, bound, count, read, sliced, suffix, removed⟩ :=
      native_owed_settle_suffix owed ran
    exact ⟨n, .checked ran bound count read sliced removed, suffix, settle_preserves_frame ran⟩
  · rw [ite_eq_right active] at ran
    cases Library.ok_inj ran
    have zero : aged.icmp.len = 0#usize := UScalar.eq_of_val_eq (by simpa using active)
    exact ⟨0, .empty zero, owed, .refl _⟩

theorem ring_count_fits {entry : StackIp R MB} {frames : List StackBoundary.Frame}
    (owed : Owes (ipMem R MB) entry.host.icmp frames) :
    entry.host.icmp.count.val + entry.host.icmp.count.val ≤ Usize.max := by
  obtain ⟨messages, _, arena⟩ := owed.slices
  have read := arena.queue_ref
  change ok entry.host.icmp.queue.to_slice = ok messages at read
  cases Library.ok_inj read
  have fits : entry.host.icmp.count.val ≤ 4 := by simpa using arena.message_room
  have capacity : (8#usize : Usize).val ≤ Usize.max := by scalar_tac
  change 8 ≤ Usize.max at capacity
  omega

end StackGlue.Poll
