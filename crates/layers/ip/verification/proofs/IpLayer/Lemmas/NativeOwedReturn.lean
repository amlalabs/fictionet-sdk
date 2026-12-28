import IpLayer.Lemmas.NativeRevalidateQueue
import Library

/-! Invert a successful family revalidation to recover the original ordered FIFO decisions. -/

open Aeneas Aeneas.Std Result
open fictionet_core.addresses (Address)
open fictionet_layer_ip IpLayerWire IpLayerQueue IpLayerReroute

set_option autoImplicit false

namespace IpLayerDropTo

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

local notation "HostState" => Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Mem" => memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6

/-- The exact returned host preserves the ring geometry and owes the original
ordered survivors at the effective clock. Every visited frame has a successful
native decision, including the literal no-route result. -/
theorem native_revalidate_owed_of_run (mem : Mem) (laws : MemLaws mem)
    {host after : HostState} (now : U64) (family : reasm.Version)
    (fs : List StackBoundary.Frame) (owed : Owes mem host.icmp fs)
    (countBound : host.icmp.count.val + host.icmp.count.val ≤ Usize.max)
    (run : Host.revalidate_owed mem host now family = ok after) :
    let effective := core.cmp.impls.OrdU64.max now host.now
    (∀ packet ∈ fs, ∃ hop, nativeOwedFrameDecision mem host family effective packet = some (ok hop)) ∧
    after = { host with icmp := after.icmp } ∧
    after.icmp.count = host.icmp.count ∧ after.icmp.size = host.icmp.size ∧
    after.icmp.start = host.icmp.start ∧
    Owes mem after.icmp (fs.filterMap (fun packet =>
      (nativeObservedHop mem host family effective packet).map
        (fun hop => { packet with nextHop := addrOf hop }))) := by
  obtain ⟨-, decided⟩ := native_revalidate_owed_decides mem laws host now family owed countBound
  obtain ⟨visited, post⟩ := decided after run
  exact ⟨visited, post.frame, post.count_eq, post.size_eq, post.start_eq, post.owes⟩

/-- Recover the surviving occurrence IDs from the actual family pass. IDs
follow the FIFO and do not depend on byte or hop equality. -/
theorem native_revalidate_owed_occurrences_of_run {Id : Type} (mem : Mem) (laws : MemLaws mem)
    {host after : HostState} (now : U64) (family : reasm.Version)
    (pending : List (Id × StackBoundary.Frame)) (owed : Owes mem host.icmp (pending.map Prod.snd))
    (countBound : host.icmp.count.val + host.icmp.count.val ≤ Usize.max)
    (run : Host.revalidate_owed mem host now family = ok after) :
    Owes mem after.icmp ((nativeOwedSurvivors
      (nativeObservedHop mem host family (core.cmp.impls.OrdU64.max now host.now)) pending).map Prod.snd) := by
  rw [nativeOwedSurvivors_frames]
  exact (native_revalidate_owed_of_run mem laws now family _ owed countBound run).2.2.2.2.2

end IpLayerDropTo
