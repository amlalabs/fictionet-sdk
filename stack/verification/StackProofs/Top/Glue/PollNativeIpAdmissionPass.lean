import StackProofs.Top.Glue.PollNativeIpAdmissionSlot

/-! The native recheck of one family over the whole ring, with the name of each
owed message: what stays is what the host's reading keeps, in its order. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerDropTo
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

local notation "HostState" => Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Mem" => memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6

open IpLayerTop.IpAdmissionView in
theorem _root_.IpLayerTop.IpAdmissionView.survivors_frames {Id : Type}
    (check : StackBoundary.Frame → Option StackBoundary.Frame)
    (pending : List (Id × StackBoundary.Frame)) :
    (survivors check pending).map Prod.snd = (pending.map Prod.snd).filterMap check := by
  rw [survivors, List.map_filterMap, List.filterMap_map]
  refine List.filterMap_congr fun entry _ => ?_
  change ((check entry.2).map fun frame => (entry.1, frame)).map Prod.snd = check entry.2
  cases check entry.2 <;> rfl

open IpLayerTop.IpAdmissionView in
/-- What stays keeps its names, and their order, from before. -/
theorem _root_.IpLayerTop.IpAdmissionView.survivors_names {Id : Type}
    (check : StackBoundary.Frame → Option StackBoundary.Frame)
    (pending : List (Id × StackBoundary.Frame)) :
    ((survivors check pending).map Prod.fst).Sublist (pending.map Prod.fst) := by
  induction pending with
  | nil => exact .slnil
  | cons entry rest ih =>
    rw [survivors, List.filterMap_cons]
    cases check entry.2 with
    | none => exact ih.cons _
    | some kept => exact ih.cons_cons _

open IpLayerTop.IpAdmissionView in
/-- Two checks one after the other leave what their composition leaves. -/
theorem _root_.IpLayerTop.IpAdmissionView.survivors_then {Id : Type}
    (first second : StackBoundary.Frame → Option StackBoundary.Frame)
    (pending : List (Id × StackBoundary.Frame)) :
    survivors second (survivors first pending) =
      survivors (fun frame => (first frame).bind second) pending := by
  rw [survivors, survivors, survivors, List.filterMap_filterMap]
  refine List.filterMap_congr fun entry _ => ?_
  cases first entry.2 <;> rfl

/-- One family's recheck returns and changes only the ring, whose size and start stay.
The ring then holds exactly the messages the host's own reading keeps, each with its
name, its octets and its order, going to the next hop the reading gives. -/
theorem _root_.IpLayerTop.IpAdmissionReads.recheck_run {Id : Type} {mem : Mem} (laws : MemLaws mem)
    {host : HostState} {view : IpAdmissionView} (reads : IpAdmissionReads mem host view)
    (now : U64) (family : reasm.Version) (pending : List (Id × StackBoundary.Frame))
    (owed : Owes mem host.icmp (pending.map Prod.snd))
    (countBound : host.icmp.count.val + host.icmp.count.val ≤ Usize.max) :
    ∃ after, Host.revalidate_owed mem host now family = ok after ∧
      after = { host with icmp := after.icmp } ∧
      after.icmp.count = host.icmp.count ∧ after.icmp.size = host.icmp.size ∧
      after.icmp.start = host.icmp.start ∧
      Owes mem after.icmp ((IpAdmissionView.survivors
        (view.recheck family (core.cmp.impls.OrdU64.max now host.now)) pending).map Prod.snd) ∧
      IpAdmissionReads mem after view := by
  obtain ⟨after, run, frame, count, size, start, owes⟩ := native_revalidate_owed_checked mem laws host
    now family _ (reads.checks family _) _ owed countBound
  refine ⟨after, run, frame, count, size, start, ?_, ?_⟩
  · rw [IpAdmissionView.survivors_frames]; exact owes
  · rw [frame]; exact reads.ring after.icmp

open IpLayerTop.IpAdmissionView in
/-- The IPv4 check leaves a message an IPv4 message. -/
theorem _root_.IpLayerTop.IpAdmissionView.recheck4_family {view : IpAdmissionView} {clock : U64}
    {frame kept : StackBoundary.Frame} (run : view.recheck4 clock frame = some kept) :
    kept.nextHop.length = 4 := by
  unfold recheck4 at run
  split at run
  · obtain ⟨hop, _, rfl⟩ := Option.map_eq_some_iff.mp run
    exact length_natBytes _ _
  · cases run

open IpLayerTop.IpAdmissionView in
/-- The IPv4 pass and then the IPv6 pass, on one reading, are `recheckBoth`. -/
theorem _root_.IpLayerTop.IpAdmissionView.recheck_both (view : IpAdmissionView) (clock : U64)
    (frame : StackBoundary.Frame) :
    (view.recheck .V4 clock frame).bind (view.recheck .V6 clock) = view.recheckBoth clock frame := by
  unfold recheckBoth
  by_cases four : frame.nextHop.length = 4
  · rw [ite_eq_left four]
    have first : view.recheck .V4 clock frame = view.recheck4 clock frame := ite_eq_left four
    rw [first]
    cases answer : view.recheck4 clock frame with
    | none => rfl
    | some kept => exact ite_eq_left (recheck4_family answer)
  · rw [ite_eq_right four]
    have first : view.recheck .V4 clock frame = some frame := ite_eq_right four
    rw [first]
    exact ite_eq_right four

/-- The IPv4 check reads neither the IPv6 addresses, the IPv6 routes nor the IPv6 router. -/
theorem _root_.IpLayerTop.IpAdmissionView.recheck_v4_ignores6 (view : IpAdmissionView) (addresses6 : Addresses6)
    (routes6 : List routes.Route6) (gateway6 : U128) (clock : U64) :
    IpAdmissionView.recheck { view with
      config := { view.config with gateway6 := gateway6 }, addresses6 := addresses6,
      routes6 := routes6 } .V4 clock = view.recheck .V4 clock := rfl

#print axioms IpAdmissionReads.recheck_run
#print axioms IpAdmissionView.recheck_both
#print axioms IpAdmissionView.recheck_v4_ignores6
#print axioms IpAdmissionView.survivors_names

end StackGlue.Poll
