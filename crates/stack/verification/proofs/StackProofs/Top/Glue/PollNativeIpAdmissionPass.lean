import StackProofs.Top.Glue.PollNativeIpAdmissionSlot

/-! The native recheck of one family over the whole ring, message by
message: what stays is what the host's reading keeps, in its order. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerDropTo
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

local notation "HostState" => Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Mem" => memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6

/-- One family's recheck returns and changes only the ring, whose size and start stay.
The ring then holds exactly the messages the host's own reading keeps, each with its
octets and its order, going to the next hop the reading gives. -/
theorem _root_.IpLayerTop.IpAdmissionReads.recheck_run {mem : Mem} (laws : MemLaws mem)
    {host : HostState} {view : IpAdmissionView} (reads : IpAdmissionReads mem host view)
    (now : U64) (family : reasm.Version) {frames : List StackBoundary.Frame} (owed : Owes mem host.icmp frames)
    (countBound : host.icmp.count.val + host.icmp.count.val ≤ Usize.max) :
    ∃ after, Host.revalidate_owed mem host now family = ok after ∧
      after = { host with icmp := after.icmp } ∧
      after.icmp.count = host.icmp.count ∧ after.icmp.most = host.icmp.most ∧ after.icmp.size = host.icmp.size ∧
      after.icmp.start = host.icmp.start ∧
      Owes mem after.icmp (recheckAll (view.recheck family (core.cmp.impls.OrdU64.max now host.now)) frames) ∧
      IpAdmissionReads mem after view := by
  obtain ⟨after, run, frame, count, most, size, start, owes⟩ := native_revalidate_owed_checked mem laws host
    now family _ (reads.checks family _) _ owed countBound
  exact ⟨after, run, frame, count, most, size, start, owes, by rw [frame]; exact reads.ring after.icmp⟩

open IpLayerTop.IpAdmissionView in
/-- The IPv4 check leaves a message an IPv4 message. -/
theorem _root_.IpLayerTop.IpAdmissionView.recheck4_family {view : IpAdmissionView} {clock : U64} {begun : Bool}
    {frame kept : StackBoundary.Frame} (run : view.recheck4 clock begun frame = some kept)
    (four : frame.nextHop.length = 4) : kept.nextHop.length = 4 := by
  unfold recheck4 at run
  split at run
  · split at run
    · split at run
      · exact Option.some.inj run ▸ four
      · cases run
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp run
      exact length_natBytes _ _
  · cases run

open IpLayerTop.IpAdmissionView in
/-- The IPv4 pass and then the IPv6 pass, on one reading, are `recheckBoth`. -/
theorem _root_.IpLayerTop.IpAdmissionView.recheck_both (view : IpAdmissionView) (clock : U64)
    (begun : Bool) (frame : StackBoundary.Frame) :
    (view.recheck .V4 clock begun frame).bind (view.recheck .V6 clock begun) = view.recheckBoth clock begun frame := by
  unfold recheckBoth
  by_cases four : frame.nextHop.length = 4
  · rw [ite_eq_left four]
    have first : view.recheck .V4 clock begun frame = view.recheck4 clock begun frame := ite_eq_left four
    rw [first]
    cases answer : view.recheck4 clock begun frame with
    | none => rfl
    | some kept => exact ite_eq_left (recheck4_family answer four)
  · rw [ite_eq_right four]
    have first : view.recheck .V4 clock begun frame = some frame := ite_eq_right four
    rw [first]
    exact ite_eq_right four

/-- The IPv4 pass over the messages owed and then the IPv6 pass leave what `recheckBoth` does. -/
theorem _root_.IpLayerTop.IpAdmissionReads.recheck_twice {mem : Mem} {host : HostState} {view : IpAdmissionView}
    (reads : IpAdmissionReads mem host view) {ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {frames : List StackBoundary.Frame}
    (owed : Owes mem ring frames) (clock : U64) :
    recheckAll (view.recheck .V6 clock) (recheckAll (view.recheck .V4 clock) frames) = recheckAll (view.recheckBoth clock) frames :=
  ((reads.checks .V4 clock).then owed _).trans (recheckAll_congr fun begun f _ => view.recheck_both clock begun f)

/-- The IPv4 check reads neither the IPv6 addresses, the IPv6 routes nor the IPv6 router. -/
theorem _root_.IpLayerTop.IpAdmissionView.recheck_v4_ignores6 (view : IpAdmissionView) (addresses6 : Addresses6)
    (routes6 : List routes.Route6) (gateway6 : U128) (clock : U64) :
    IpAdmissionView.recheck { view with
      config := { view.config with gateway6 := gateway6 }, addresses6 := addresses6,
      routes6 := routes6 } .V4 clock = view.recheck .V4 clock := rfl

end StackGlue.Poll
