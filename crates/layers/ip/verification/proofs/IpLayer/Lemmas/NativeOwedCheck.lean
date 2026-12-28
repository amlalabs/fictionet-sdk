import IpLayer.Lemmas.NativeRevalidateQueue

/-! The recheck of one family as a function on frames. A check that agrees with
the native hop decision gives the whole returned ring. -/

open Aeneas Aeneas.Std Result
open fictionet_core.addresses (Address)
open fictionet_layer_ip IpLayerWire IpLayerQueue IpLayerReroute

set_option autoImplicit false

namespace IpLayerDropTo

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

local notation "HostState" => Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Mem" => memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6

/-- Of a hop and a packet, the native decision is made, and it is what `check` says of the frame they make. -/
def NativeOwedCheckReads (mem : Mem) (family : reasm.Version) (now : U64)
    (check : StackBoundary.Frame → Option StackBoundary.Frame) (host : HostState) : Prop :=
  ∀ (hop : Address) (packet : Slice U8), ∃ chosen,
    nativeOwedFrameDecision mem host family now ⟨addrOf hop, wire packet.val, 0⟩ = some (ok chosen) ∧
      chosen.map (fun next => ⟨addrOf next, wire packet.val, 0⟩) = check ⟨addrOf hop, wire packet.val, 0⟩

/-- The recheck of one family answers, changes only the ring, and leaves in it
exactly the frames the check keeps, in their order. -/
theorem native_revalidate_owed_checked (mem : Mem) (laws : MemLaws mem) (host : HostState)
    (now : U64) (family : reasm.Version)
    (check : StackBoundary.Frame → Option StackBoundary.Frame)
    (reads : NativeOwedCheckReads mem family (core.cmp.impls.OrdU64.max now host.now) check host)
    (fs : List StackBoundary.Frame) (owed : Owes mem host.icmp fs)
    (countBound : host.icmp.count.val + host.icmp.count.val ≤ Usize.max) :
    ∃ after, Host.revalidate_owed mem host now family = ok after ∧
      after = { host with icmp := after.icmp } ∧
      after.icmp.count = host.icmp.count ∧ after.icmp.size = host.icmp.size ∧
      after.icmp.start = host.icmp.start ∧ Owes mem after.icmp (fs.filterMap check) := by
  have read : ∀ f ∈ fs, ∃ chosen,
      nativeOwedFrameDecision mem host family (core.cmp.impls.OrdU64.max now host.now) f = some (ok chosen) ∧
      chosen.map (fun hop => { f with nextHop := addrOf hop }) = check f := fun f there => by
    obtain ⟨hop, packet, rfl⟩ := owed_frame_form owed there
    exact reads hop packet
  obtain ⟨returns, ran⟩ := native_revalidate_owed_decides mem laws host now family owed countBound
  obtain ⟨after, run⟩ := returns fun f there => (read f there).imp fun _ made => made.1
  have left := (ran after run).2
  refine ⟨after, run, left.frame, left.count_eq, left.size_eq, left.start_eq, ?_⟩
  rw [← List.filterMap_congr fun f there => ?_]
  · exact left.owes
  · obtain ⟨chosen, decided, agrees⟩ := read f there
    rw [nativeObservedHop_eq decided, agrees]

#print axioms native_revalidate_owed_checked

end IpLayerDropTo
