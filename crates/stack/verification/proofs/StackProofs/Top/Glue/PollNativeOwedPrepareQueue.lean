import StackProofs.Top.Glue.PollNativeOwedPrepareExpire
import IpLayer.Lemmas.SettleDrops
import StackProofs.Lemmas.Driven.IpMemory

/-! The exact native owed queue before and after the preparation stages. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open StackEffect (StackIp)
open StackDifftest (StackHost)
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)
open IpLayerQueue FictionetSpec.Ip

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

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

/-- Settling drops only IPv6 packets at the head of the queue. -/
theorem native_prepare_settle_queue {aged settled : StackHost R MB} {clock : U64}
    {frames : List StackBoundary.Frame} (small : aged.payload_max.2.val ≤ 65535)
    (owed : Owes (ipMem R MB) aged.icmp frames)
    (ran : (if aged.icmp.len != 0#usize then Host.settle_owed (ipMem R MB) aged clock else ok aged) = ok settled) :
    ∃ gone left, frames = gone ++ left ∧ (∀ f ∈ gone, byteAt f.bytes 0 / 16 = 6) ∧
      Owes (ipMem R MB) settled.icmp left ∧ NativePrepareHostFrame { aged with icmp := settled.icmp } settled := by
  split at ran
  · obtain ⟨gone, left, parts, six, owes, -⟩ :=
      IpLayerFrontFitting.settle_owed_drops_six StackDriven.ipMem_laws small owed ran
    exact ⟨gone, left, parts, six, owes, settle_preserves_frame ran⟩
  · cases Library.ok_inj ran
    exact ⟨[], frames, rfl, nofun, owed, .refl _⟩

theorem ring_count_fits {entry : StackIp R MB} {frames : List StackBoundary.Frame}
    (owed : Owes (ipMem R MB) entry.host.icmp frames) :
    entry.host.icmp.count.val + entry.host.icmp.count.val ≤ Usize.max := by
  obtain ⟨_, holds, _⟩ := owed
  obtain ⟨messages, _, arena⟩ := holds.slices
  have read := arena.queue_ref
  change ok entry.host.icmp.queue.to_slice = ok messages at read
  cases Library.ok_inj read
  have fits : entry.host.icmp.count.val ≤ 16 := by simpa using arena.message_room
  have capacity : (32#usize : Usize).val ≤ Usize.max := by scalar_tac
  change 32 ≤ Usize.max at capacity
  omega

end StackGlue.Poll
