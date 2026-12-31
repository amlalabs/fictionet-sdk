import IpLayer.Lemmas.NativeRevalidateQueue
import IpLayer.Top.Admission.RecheckAll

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
    (check : Bool → StackBoundary.Frame → Option StackBoundary.Frame) (host : HostState) : Prop :=
  ∀ (begun : Bool) (hop : Address) (packet : Slice U8), ∃ chosen,
    nativeOwedFrameDecision mem host family begun now ⟨addrOf hop, wire packet.val, 0⟩ = some (ok chosen) ∧
      chosen.map (fun next => ⟨addrOf next, wire packet.val, 0⟩) = check begun ⟨addrOf hop, wire packet.val, 0⟩

/-- The recheck of one family answers, changes only the ring, and leaves in it
exactly the frames the check keeps, in their order. -/
theorem native_revalidate_owed_checked (mem : Mem) (laws : MemLaws mem) (host : HostState)
    (now : U64) (family : reasm.Version)
    (check : Bool → StackBoundary.Frame → Option StackBoundary.Frame)
    (reads : NativeOwedCheckReads mem family (core.cmp.impls.OrdU64.max now host.now) check host)
    (fs : List StackBoundary.Frame) (owed : Owes mem host.icmp fs)
    (countBound : host.icmp.count.val + host.icmp.count.val ≤ Usize.max) :
    ∃ after, Host.revalidate_owed mem host now family = ok after ∧
      after = { host with icmp := after.icmp } ∧
      after.icmp.count = host.icmp.count ∧ after.icmp.most = host.icmp.most ∧ after.icmp.size = host.icmp.size ∧
      after.icmp.start = host.icmp.start ∧ Owes mem after.icmp (IpLayerTop.recheckAll check fs) := by
  have read (begun : Bool) : ∀ f ∈ fs, ∃ chosen,
      nativeOwedFrameDecision mem host family begun (core.cmp.impls.OrdU64.max now host.now) f = some (ok chosen) ∧
      chosen.map (fun hop => { f with nextHop := addrOf hop }) = check begun f := fun f there => by
    obtain ⟨hop, packet, rfl⟩ := owed_frame_form owed there
    exact reads begun hop packet
  obtain ⟨returns, ran⟩ := native_revalidate_owed_decides mem laws host now family owed countBound
  obtain ⟨after, run⟩ := returns fun begun f there => (read begun f there).imp fun _ made => made.1
  have left := ran after run
  refine ⟨after, run, left.frame, left.count_eq, left.most_eq, left.size_eq, left.start_eq, ?_⟩
  rw [← IpLayerTop.recheckAll_congr fun begun f there => ?_]
  · exact left.owes
  · obtain ⟨chosen, decided, agrees⟩ := read begun f there
    rw [nativeObservedHop_eq decided, agrees]

/-- A second check after the native one leaves what the two leave together. -/
theorem NativeOwedCheckReads.then {mem : Mem} {family : reasm.Version} {now : U64} {host : HostState}
    {check : Bool → StackBoundary.Frame → Option StackBoundary.Frame} (reads : NativeOwedCheckReads mem family now check host)
    {ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {fs : List StackBoundary.Frame} (owed : Owes mem ring fs)
    (second : Bool → StackBoundary.Frame → Option StackBoundary.Frame) :
    IpLayerTop.recheckAll second (IpLayerTop.recheckAll check fs) =
      IpLayerTop.recheckAll (fun begun f => (check begun f).bind (second begun)) fs := by
  have made (begun : Bool) : ∀ f ∈ fs, check begun f =
      ((nativeObservedHop mem host family begun now f).map addrOf).map fun hop => { f with nextHop := hop } := fun f there => by
    obtain ⟨hop, packet, rfl⟩ := owed_frame_form owed there
    obtain ⟨chosen, decided, agrees⟩ := reads begun hop packet
    rw [nativeObservedHop_eq decided, ← agrees, Option.map_map]
    rfl
  refine IpLayerTop.recheckAll_then (fun begun f there f' left => ?_) ?_
  · rw [made begun f there] at left
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp left
    rfl
  · rw [List.filterMap_congr fun f there => made false f ((List.dropWhile_sublist _).subset there)]
    obtain ⟨held, holds, rfl⟩ := owed
    exact OwedMessage.rehop_starts (nativeObservedHop_oneWay mem host family false now) holds.sound holds.begun

end IpLayerDropTo
