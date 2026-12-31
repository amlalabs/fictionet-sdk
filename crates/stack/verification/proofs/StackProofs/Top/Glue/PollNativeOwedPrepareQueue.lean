import StackProofs.Top.Glue.PollNativeOwedPrepareExpire
import IpLayer.Lemmas.SettleDrops
import StackProofs.Lemmas.Driven.IpMemory

/-! The exact native owed queue before and after the preparation stages. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open StackEffect (StackIp)
open StackDifftest (StackHost)
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)
open IpLayerQueue FictionetSpec.Ip

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

/-- Settlement writes the ring and the clock, and nothing else. -/
private theorem settle_preserves_frame {aged settled : StackHost im} {clock : U64}
    (ran : Host.settle_owed (ipMem im) aged clock = ok settled) :
    NativePrepareHostFrame { aged with icmp := settled.icmp } settled := by
  unfold Host.settle_owed at ran
  obtain ⟨⟨entries, _⟩, read, ran⟩ := Library.bind_ok_inv ran
  obtain rfl : aged.path_mtu_entries = entries := by split at read <;> exact (Library.ok_pair_inj read).1
  simp only [uncurry_apply_pair] at ran
  iterate 3 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  split at ran
  · obtain ⟨⟨_, _⟩, tick, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    have frame := tick_preserves_frame tick
    exact ⟨rfl, frame.reports, frame.len4, frame.len6, frame.config, frame.sizes, frame.clock⟩
  · cases Library.ok_inj ran
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩

/-- Settling drops only IPv6 packets at the head of the queue. -/
theorem native_prepare_settle_queue {aged settled : StackHost im} {clock : U64}
    {frames : List StackBoundary.Frame} (small : aged.payload_max.2.val ≤ 65535)
    (owed : Owes (ipMem im) aged.icmp frames)
    (ran : (if aged.icmp.len != 0#usize then Host.settle_owed (ipMem im) aged clock else ok aged) = ok settled) :
    ∃ gone left, IpLayerFrontFitting.WholeDrops (byteAt ·.bytes 0 / 16 = 6) frames gone left ∧
      Owes (ipMem im) settled.icmp left ∧ NativePrepareHostFrame { aged with icmp := settled.icmp } settled := by
  split at ran
  · obtain ⟨gone, left, went, owes, -⟩ :=
      IpLayerFrontFitting.settle_owed_drops_six small owed ran
    exact ⟨gone, left, went, owes, settle_preserves_frame ran⟩
  · cases Library.ok_inj ran
    exact ⟨[], frames, .nil, owed, .refl _⟩

end StackGlue.Poll
